"""Exact exchange closure on top of twinall.py (size-first partitions; see ADJACENT.md section 1).

A size-maximum partition admits no admissible partition with a larger bipartite part. Here every vertex of the
cycle D and of the extra components SX of P3 is named and those components are closed (no further P3-neighbours),
so for small sets OUT (named P3 vertices) and IN (the uncoloured cycle vertex y and/or 3-part vertices whose
P3-neighbours are known) we can decide exactly whether

    S3' = (S3 - OUT) + IN,   |IN| = |OUT| + 1,   every vertex of OUT placed in a 3-part or left uncoloured

is admissible. If it is, the witness is impossible and a sound nogood is added (CEGAR).

Admissibility as checked (sufficient conditions only, so every nogood is sound):
  * S3' is bipartite: exact, because all P3-neighbours of the vertices of IN are named, except that the vertices of
    IN together may have ONE unnamed P3-neighbour (it lies in an unnamed component and cannot close a cycle alone);
  * each placed vertex o goes to a 3-part P in which it has at most 2 neighbours after IN is removed and the vertices
    placed before it are added (greedy 3-colouring);
  * exactly one vertex is uncoloured afterwards: y if y is not in IN, otherwise one vertex of OUT.
Nogood: fix a 2-colouring of S3'. The exchange stays admissible while no edge appears inside a colour class, the
unnamed-P3 counts of IN do not
grow, and each placed vertex still has at most 2 neighbours left in its target part.

usage: python3 xch.py [L=5] [M=40] [OPTS=named,...] [SX=K2,K2 | P4] [KMAX=2] [TL=900] [ROUNDS=60] [OUT=w.json] [HYP=...]
HYP (optional hypotheses on how twins meet the extra components), comma separated:  i:j  = twin x_i adjacent to SX vertex number j
"""
import sys, os, json, time, itertools
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import twinall

def comp_spec(name):
    if name == 'K2': return (2, [(0, 1)])
    if name[0] == 'P': n = int(name[1:]); return (n, [(i, i + 1) for i in range(n - 1)])
    raise ValueError(name)

def bipartite(vs, adj):
    col = {}
    for s in vs:
        if s in col: continue
        col[s] = 0; st = [s]
        while st:
            a = st.pop()
            for b in adj[a]:
                if b not in vs: continue
                if b not in col: col[b] = 1 - col[a]; st.append(b)
                elif col[b] == col[a]: return False
    return True

def violations(w, kmax=2, limit=150):
    """all admissible exchanges that enlarge the bipartite part, smallest first"""
    L, M, SX = w['L'], w['M'], w['SX']; C = list(range(L)); part = w['part']; U = w['U']
    adj = {i: set() for i in range(M)}
    for a, b in w['edges']: adj[a].add(b); adj[b].add(a)
    outside = [i for i in range(L, M) if part[i] in (0, 1) and w['used'][i] and U[i][2] <= 1]
    def d3(o, P): return sum(1 for k in adj[o] if part[k] == P) + U[o][P]
    out = []; seen = set()
    for y in C:
        S3 = [c for c in C if c != y] + SX
        for k in range(0, kmax + 1):
            for OUT in itertools.combinations(S3, k):
                base = set(S3) - set(OUT)
                for with_y in (True, False):
                    if with_y and k == 0: continue
                    b0 = base | ({y} if with_y else set())
                    if not bipartite(b0, adj): continue
                    cand = [p for p in outside if bipartite(b0 | {p}, adj)]
                    need = k + 1 - (1 if with_y else 0)
                    for INo in itertools.combinations(cand, need):
                        if sum(U[p][2] for p in INo) > 1: continue
                        if not bipartite(b0 | set(INo), adj): continue
                        # placement
                        unc_opts = list(OUT) if with_y else [None]
                        done = False
                        for unc in unc_opts:
                            placed = [o for o in OUT if o != unc]
                            for order in itertools.permutations(placed):
                                for parts in itertools.product((0, 1), repeat=len(order)):
                                    ok = True; info = []
                                    for idx, (o, P) in enumerate(zip(order, parts)):
                                        sub = [i for i in INo if part[i] == P and i in adj[o]]
                                        add = [o2 for o2, P2 in zip(order[:idx], parts[:idx]) if P2 == P and o2 in adj[o]]
                                        if d3(o, P) - len(sub) + len(add) > 2: ok = False; break
                                        info.append((o, P, len(add), sub))
                                    if ok:
                                        key = (y, OUT, with_y, INo)
                                        if key not in seen:
                                            seen.add(key); out.append(dict(y=y, OUT=list(OUT), with_y=with_y, IN=list(INo), unc=unc, place=info))
                                        done = True; break
                                if done: break
                            if done: break
                        if len(out) >= limit: return out
    return out

class Nogoods:
    def __init__(self, m, Xv):
        self.m, self.X = m, Xv; self.le = {}; self.gu = {}
    def le_lit(self, o, P, val):
        k = (o, P, val)
        if k not in self.le:
            b = self.m.NewBoolVar(''); e = self.X['d'](o, P)
            self.m.Add(e <= val).OnlyEnforceIf(b); self.m.Add(e >= val + 1).OnlyEnforceIf(b.Not()); self.le[k] = b
        return self.le[k]
    def place_lit(self, o, P, IN, nadd):
        # o has at most 2 neighbours in part P once IN is removed and nadd earlier placed neighbours are added
        k = (o, P, IN, nadd)
        if k not in self.le:
            b = self.m.NewBoolVar(''); e = self.X['d'](o, P) - sum(self.X['N'][o, i, P] for i in IN)
            self.m.Add(e <= 2 - nadd).OnlyEnforceIf(b); self.m.Add(e >= 3 - nadd).OnlyEnforceIf(b.Not()); self.le[k] = b
        return self.le[k]
    def gu_lit(self, p, val):
        k = (p, val)
        if k not in self.gu: self.gu[k] = self.X['ge'](self.X['U'][p, 2], val)
        return self.gu[k]
    def add(self, w, v):
        E, B = self.X['E'], self.X['B']; L, SX = w['L'], w['SX']; named3 = set(range(L)) | set(SX)
        es = {(min(a, b), max(a, b)) for a, b in w['edges']}
        S3n = (set(range(L)) - {v['y']}) | set(SX)
        new = (S3n - set(v['OUT'])) | set(v['IN']) | ({v['y']} if v['with_y'] else set())
        # 2-colour the new bipartite part; it stays bipartite as long as no edge appears inside a colour class
        adj = {i: set() for i in new}
        for a, b in es:
            if a in new and b in new: adj[a].add(b); adj[b].add(a)
        col = {}
        for s0 in sorted(new):
            if s0 in col: continue
            col[s0] = 0; st = [s0]
            while st:
                a = st.pop()
                for b in adj[a]:
                    if b not in col: col[b] = 1 - col[a]; st.append(b)
        lits = []
        for p in v['IN']:
            for s in new:
                if s != p and col[s] == col[p] and not (p in named3 and s in named3):
                    if s in v['IN'] and s < p: continue
                    lits.append(E[p, s])
            lits.append(self.gu_lit(p, w['U'][p][2] + 1))
            u_ = self.X.get('used', {}).get(p, True) if isinstance(self.X.get('used', {}), dict) else True
            if u_ is not True: lits.append(u_.Not())      # the mover must exist (hist referee report 7, error A'): an unused slot has no edges
        for o, P, nadd, sub in v['place']:
            lits.append(self.place_lit(o, P, tuple(v['IN']), nadd).Not())
        self.m.AddBoolOr(lits)

if __name__ == '__main__':
    a = dict(x.split('=') for x in sys.argv[1:])
    opts = tuple(a['OPTS'].split(',')) if a.get('OPTS') else ()
    L = int(a.get('L', 5)); sx = [comp_spec(n) for n in a['SX'].split(',')] if a.get('SX') else []
    tw = ([] if a['TW'] == 'none' else [int(x) for x in a['TW'].split(',')]) if a.get('TW') else None
    twinall.load_cat()
    m, Xv = twinall.build(L=L, M=int(a.get('M', 40)), opts=opts, tw=tw, sx=sx, nfix=int(a.get('NFIX', 0))); E = Xv['E']
    scen = a.get('SCEN', '')
    if scen:
        # Exit scenarios (EXIT.md). Designated slots F[0..]; Z-components are the SX paths, ends = first and last vertex.
        F = Xv['FIX']; U = Xv['U']; club = Xv['club']; SXl = Xv['SX']; C = list(range(L))
        comps = []; off = 0
        for n, _ in sx: comps.append(SXl[off:off + n]); off += n
        def waiting(xv, yv, comp, cvert):
            """xv: unmoved K3-club vertex with P3-neighbours exactly cvert and the two ends of comp, adjacent to yv;
            yv: the vertex that left that cycle (now a K3-club vertex of a 3-part), adjacent to the two ends"""
            ends = (comp[0], comp[-1])
            m.Add(club[xv] == 1); m.Add(U[xv, 2] == 0); m.Add(E[xv, yv] == 1)
            for c in C: m.Add(E[xv, c] == (1 if c == cvert else 0))
            for k in SXl: m.Add(E[xv, k] == (1 if k in ends else 0))
            m.Add(club[yv] == 1)
            for k in comp: m.Add(E[yv, k] == (1 if k in ends else 0))
        def twin(xv, cvert):
            m.Add(club[xv] == 1); m.Add(U[xv, 2] == 0)
            for c in C: m.Add(E[xv, c] == (1 if c in ((cvert - 1) % L, cvert, (cvert + 1) % L) else 0))
            for k in SXl: m.Add(E[xv, k] == 0)
        # SCEN = comma list of  slot:kind  with kind 'w<j>' (last extra of a waiting twin of leftover j) or 't' (pure twin)
        items = [it.split(':') for it in scen.split('+')]; ys = {}; fi = 0
        for slot, kind in items:
            slot = int(slot)
            if kind == 't': twin(F[fi], slot); fi += 1
            elif kind[0] == 'n':
                # non-twin refill seen just after it: slot is the entrant x; y = F[fi] is a K3-club vertex adjacent to the two
                # cycle neighbours of x, not to x, and to both vertices of the K2 component j (its two later arrivals)
                j = int(kind[1:]); yv = F[fi]; fi += 1; m.Add(club[yv] == 1)
                for c in C: m.Add(E[yv, c] == (1 if c in ((slot - 1) % L, (slot + 1) % L) else 0))
                for k in SXl: m.Add(E[yv, k] == (1 if k in comps[j] else 0))
                if 'ypure' in opts: m.Add(U[yv, 2] == 0)
            else:
                j = int(kind[1:])
                if j not in ys:
                    ys[j] = F[fi]; fi += 1
                    for c in C[1:]: m.Add(E[ys[j], c] == 0)            # y was not adjacent to the unmoved cycle vertices
                waiting(F[fi], ys[j], comps[j], slot); fi += 1
        assert fi <= len(F), 'increase NFIX'
        for f in F[:fi]:                                           # mates of designated vertices are named
            for p in (0, 1): m.AddBoolOr([Xv['ge'](U[f, p], 1).Not(), Xv['inp'](f, p).Not(), Xv['full']])
    for h in (a['HYP'].split(',') if a.get('HYP') else []):
        i, j = h.split(':'); m.Add(E[Xv['X'][int(i)], Xv['SX'][int(j)]] == 1)
    ng = Nogoods(m, Xv); nx_ = 0; nc = 0; t0 = time.time(); kmax = int(a.get('KMAX', 2))
    for rnd in range(int(a.get('ROUNDS', 60))):
        r, w = twinall.solve(m, Xv, tl=float(a.get('TL', 900)))
        if not w: print('round', rnd, r, 'exchange nogoods', nx_, 'catalogue nogoods', nc, f'{time.time()-t0:.0f}s', a, flush=True); break
        vio = violations(w, kmax=kmax)
        bad = [] if 'nocat' in opts else twinall.bad_sets(w)
        print('round', rnd, 'SAT; used', sum(w['used']), '| exchanges', len(vio), '| reducible/K6', len(bad), '| nogoods so far', nx_, nc,
              f'{time.time()-t0:.0f}s', '| first:', ({k: vio[0][k] for k in ('y', 'OUT', 'with_y', 'IN')} if vio else None), flush=True)
        if not vio and not bad:
            json.dump(w, open(a.get('OUT', 'xch_wit.json'), 'w')); print('CLEAN witness written', a, flush=True); break
        for v in vio: ng.add(w, v); nx_ += 1
        es = set(map(tuple, w['edges']))
        for S in bad:
            m.AddBoolOr([E[i, k].Not() if (i, k) in es else E[i, k] for i, k in itertools.combinations(sorted(S), 2)]); nc += 1
