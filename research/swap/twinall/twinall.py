"""Static test of the exit rule R2 (research/swap/SIZE_FIRST.md): on an active odd cycle D of length L >= 5 in a
size-first (Pi-minimum) partition, can EVERY vertex c_1..c_{L-1} have a type B twin (a vertex of a K3 component of a
3-part adjacent on D to exactly c_{i-1}, c_i, c_{i+1})?  c_0 is the entrant and needs no twin.

UNSAT => some unmoved vertex of D has no type B twin, so it can exit without ever being replaced by a twin move.
SAT   => a local structure consistent with every encoded fact (a candidate only).

Pool model: slots 0..L-1 = D (in P3), slots L..2L-2 = the twins x_1..x_{L-1}, the rest free 3-part vertices.
Vertices of P3 off D are never named (they appear as counts U[.,2]). A vertex may have unnamed 3-part neighbours only
if the pool is full, so UNSAT is sound for every M.

Facts (all hold for size-first partitions; see README.md here for sources):
  cyc   D induced, full component of P3 + v; each c has >= 3 neighbours in each 3-part; degrees 8 or 9
  L4    c with exactly 3 neighbours in a 3-part: they form a K3 full component                    (CR Lemma 4)
  L6a   c with >= 2 neighbours in a K3 full component is joined to it                             (CR Lemma 5(a))
  5a    c with 4 neighbours in P_p, two of them in different K3 components: c is joined to one    (P_p + c not 3-col.)
  F6    y in 3-part a, b the other 3-part: d_b(y) >= 3 or d_b(y) >= d_a(y)                         (equal sizes)
  C1    y outside P3 with <= 1 P3-neighbour off D: for every v in D, y has two neighbours on D - v at odd distance
  S     Lemma S (two-swap) for every named outside vertex and every pair v, q on D
  T2    (option t2) fork A's Lemma T2 for twins with no P3-neighbour off D
  cat   no K6, no induced d1-AT catalogue graph among named vertices (lazy)
usage: python3 twinall.py [L=5] [M=30] [OPTS=pure,t2,ent,named,nb,no23,nocat] [TL=600] [ROUNDS=60] [OUT=wit.json] [TW=1,2,3,4]
"""
import sys, os, json, time, itertools, networkx as nx
from ortools.sat.python import cp_model
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', '..', 'pathclub'))
import cat
ROOT = os.path.join(HERE, '..', '..', '..')

def load_cat():
    C = set(); minE = {}
    for l in open(os.path.join(ROOT, 'data', 'catalogue', 'd1AT_minimal_6to9.g6')):
        l = l.strip()
        if l:
            g = nx.from_graph6_bytes(l.encode()); C.add(cat.cert(g)); n = g.number_of_nodes()
            minE[n] = min(minE.get(n, 99), g.number_of_edges())
    cat.CAT, cat.MINE = C, minE

def good_patterns(L):
    """subsets J of the cycle such that for every v in D some two vertices of J - v are at odd distance in the path D - v"""
    good = set()
    for mask in range(1 << L):
        J = [i for i in range(L) if mask >> i & 1]; ok = True
        for v in range(L):
            pos = {(v + 1 + t) % L: t for t in range(L - 1)}          # positions along the path D - v
            if not any((pos[a] - pos[b]) % 2 for a, b in itertools.combinations([j for j in J if j != v], 2)): ok = False; break
        if ok: good.add(mask)
    return good

def build(L=5, M=30, opts=(), tw=None, sx=(), nfix=0):
    # nfix: designated 3-part slots 2L-1 .. 2L-2+nfix (always used, not subject to the free-slot symmetry rules)
    # sx: extra closed components of P3 off the cycle, each (n, edges); their slots come after the 3-part pool
    nsx = sum(n for n, _ in sx); SX = list(range(M, M + nsx))
    m = cp_model.CpModel(); V = range(M + nsx); C = list(range(L)); O = [i for i in range(M) if i >= L]
    tw = list(range(1, L)) if tw is None else tw
    X = {i: L + i - 1 for i in tw}; NF = 2 * L - 1
    E = {}
    for i in V:
        for k in V:
            if i < k: E[i, k] = E[k, i] = m.NewBoolVar(f'e{i}_{k}')
    B = {i: m.NewBoolVar(f'b{i}') for i in O}                         # B[i] = 1: part index 1; else part index 0
    def inp(i, p): return B[i] if p else B[i].Not()
    U = {(i, p): m.NewIntVar(0, 9, f'u{i}_{p}') for i in V for p in range(3)}
    used = {i: (True if (i < NF or i >= M) else m.NewBoolVar(f'used{i}')) for i in V}
    for i in X.values(): used[i] = True
    FIX = list(range(NF, NF + nfix))
    for i in range(L, NF):
        if i not in X.values(): used[i] = m.NewBoolVar(f'used{i}')
    for i in FIX: used[i] = True
    free = [i for i in O if used[i] is not True]
    for a, b in zip(free, free[1:]): m.AddImplication(used[b], used[a])       # prefix use
    full = m.NewBoolVar('full')
    for i in free:
        m.AddImplication(full, used[i])
        for k in V:
            if k != i: m.AddImplication(E[i, k], used[i])
        for p in range(3): m.Add(U[i, p] == 0).OnlyEnforceIf(used[i].Not())
    if not free: m.Add(full == 1)
    N = {}
    for i in V:
        for k in O:
            if i == k: continue
            for p in (0, 1):
                n = m.NewBoolVar(''); m.AddBoolAnd([E[i, k], inp(k, p)]).OnlyEnforceIf(n)
                m.AddBoolOr([E[i, k].Not(), inp(k, p).Not(), n]); N[i, k, p] = n
    def d(i, p):
        if p == 2: return sum(E[i, c] for c in C + SX if c != i) + U[i, 2]
        return sum(N[i, k, p] for k in O if k != i) + U[i, p]
    def imp(conds, concl):
        lits = [c.Not() for c in conds if c is not True] + [c for c in concl if c is not False]
        if any(c is False for c in conds) or any(c is True for c in concl): return
        m.AddBoolOr(lits)
    def on(ct, conds):
        cs = [c for c in conds if c is not True]
        return ct.OnlyEnforceIf(cs) if cs else ct
    def lit(expr, lo, hi=None):                    # literal <=> lo <= expr <= hi
        b = m.NewBoolVar('')
        if hi is None or hi == lo:
            m.Add(expr == lo).OnlyEnforceIf(b); m.Add(expr != lo).OnlyEnforceIf(b.Not())
        else: raise ValueError
        return b
    def ge(expr, k):
        b = m.NewBoolVar(''); m.Add(expr >= k).OnlyEnforceIf(b); m.Add(expr <= k - 1).OnlyEnforceIf(b.Not()); return b
    # a free slot is used only for a neighbour of a cycle vertex or a mate of a twin
    for i in free:
        sup = [E[i, c] for c in C]
        for x in X.values():
            for p in (0, 1): sup.append(N[x, i, p] if True else None)
        same = []
        for x in X.values():
            t = m.NewBoolVar(''); m.AddBoolAnd([E[i, x], B[i]]).OnlyEnforceIf([t, B[x]]); m.AddBoolAnd([E[i, x], B[i].Not()]).OnlyEnforceIf([t, B[x].Not()])
            same.append(t)
        m.AddBoolOr([used[i].Not()] + [E[i, c] for c in C + SX + FIX] + same)
    # symmetry: free slots sorted by (part, cycle neighbourhood), decreasing
    key = {i: (1 << L) * B[i] + sum((1 << c) * E[i, c] for c in C) for i in free}
    for a_, b_ in zip(free, free[1:]): m.Add(key[a_] >= key[b_]).OnlyEnforceIf(used[b_])
    if 'named' in opts: m.Add(full == 0)       # sound only if M >= L + 7L + 2(L-1) (all cycle neighbours and twin mates fit)
    # degrees
    for i in V:
        tot = sum(d(i, p) for p in range(3))
        on(m.Add(tot <= 9), [used[i]]); on(m.Add(tot >= 8), [used[i]])
    # extra closed P3 components
    off = M
    for n, edges in sx:
        es = {(min(a, b), max(a, b)) for a, b in edges}
        for a in range(n):
            m.Add(U[off + a, 2] == 0)
            for c in C: m.Add(E[off + a, c] == 0)
            for k in SX:
                if k > off + a:
                    m.Add(E[off + a, k] == (1 if (k < off + n and (a, k - off) in es) else 0))
        off += n
    def extras(y): return U[y, 2] + sum(E[y, k] for k in SX)      # P3-neighbours of y off the cycle
    # unnamed 3-part neighbours only when the pool is full
    for i in C:                                    # every neighbour of a cycle vertex is named, unless the pool is full
        for p in (0, 1):
            un = ge(U[i, p], 1); m.AddImplication(un, full)
    for x in X.values():                           # so are the two mates of a twin
        for p in (0, 1):
            un = ge(U[x, p], 1); m.AddBoolOr([un.Not(), inp(x, p).Not(), full])
    # cyc
    for i in C:
        m.Add(U[i, 2] == 0)
        for k in C:
            if i < k: m.Add(E[i, k] == (1 if (k - i) in (1, L - 1) else 0))
        for p in (0, 1): m.Add(d(i, p) >= 3)
    # club[k]: k lies in a K3 full component of its 3-part
    club = {k: m.NewBoolVar(f'club{k}') for k in O}
    for k in O:
        for p in (0, 1):
            ck = [club[k], inp(k, p)]
            m.Add(d(k, p) == 2).OnlyEnforceIf(ck)
            for j in O:
                if j == k: continue
                imp(ck + [N[k, j, p]], [club[j]])
                for j2 in O:
                    if j2 <= j or j2 == k: continue
                    imp(ck + [N[k, j, p], N[k, j2, p]], [E[j, j2]])
                    for c in C:                                               # L6a
                        for a, b, e in ((k, j, j2), (k, j2, j), (j, j2, k)):
                            imp(ck + [N[k, j, p], N[k, j2, p], E[c, a], E[c, b]], [E[c, e]])
    eq3 = {}; eq4 = {}
    for c in C:
        for p in (0, 1):
            eq3[c, p] = lit(d(c, p), 3); eq4[c, p] = lit(d(c, p), 4)
            for k in O:                                                       # L4
                imp([eq3[c, p], N[c, k, p]], [club[k]])
                for k2 in O:
                    if k2 > k: imp([eq3[c, p], N[c, k, p], N[c, k2, p]], [E[k, k2]])
            # 5a: two neighbours in different K3 components => c has two neighbours in one of them
            for k in O:
                for k2 in O:
                    if k2 <= k: continue
                    cond = [eq4[c, p], N[c, k, p], N[c, k2, p], club[k], club[k2], E[k, k2].Not()]
                    alts = []
                    for a in (k, k2):
                        un = ge(U[a, p], 1); alts.append(un)                  # a mate is unnamed: cannot tell
                        for j in O:
                            if j in (k, k2): continue
                            t = m.NewBoolVar(''); m.AddBoolAnd([N[a, j, p], E[c, j]]).OnlyEnforceIf(t); alts.append(t)
                    imp(cond, alts)
    # F6 between the two 3-parts
    for y in O:
        for a in (0, 1):
            b = 1 - a; g1 = ge(d(y, b), 3); g2 = m.NewBoolVar('')
            m.Add(d(y, b) >= d(y, a)).OnlyEnforceIf(g2)
            imp([used[y], inp(y, a)], [g1, g2])
    # C1 (exact on the named part of P3): a 3-part vertex with at most one unnamed P3-neighbour must, for every choice
    # of the uncoloured cycle vertex, have two named P3-neighbours at odd distance in one component
    S3N = C + SX; nb3 = {i: set() for i in S3N}
    for i in C: nb3[i] |= {C[(i - 1) % L], C[(i + 1) % L]}
    off = M
    for n, edges in sx:
        for a_, b_ in edges: nb3[off + a_].add(off + b_); nb3[off + b_].add(off + a_)
        off += n
    def has_odd_pair(J, v):
        col = {}
        for s0 in S3N:
            if s0 == v or s0 in col: continue
            col[s0] = (s0, 0); st = [s0]
            while st:
                a_ = st.pop()
                for b_ in nb3[a_]:
                    if b_ != v and b_ not in col: col[b_] = (s0, 1 - col[a_][1]); st.append(b_)
        Jv = [j for j in J if j != v]
        return any(col[a_][0] == col[b_][0] and col[a_][1] != col[b_][1] for a_, b_ in itertools.combinations(Jv, 2))
    e2 = {y: ge(U[y, 2], 2) for y in O}
    for mask in range(1 << len(S3N)):
        J = [S3N[t] for t in range(len(S3N)) if mask >> t & 1]
        if all(has_odd_pair(J, v) for v in C): continue
        for y in O:
            imp([used[y], e2[y].Not()] + [E[y, c] if c in J else E[y, c].Not() for c in S3N], [])
    # Lemma S
    for x in O:
        for p in (0, 1):
            for v in C:
                for q in C:
                    if q == v: continue
                    adj = 1 if abs(q - v) in (1, L - 1) else 0
                    a = d(x, 2) - E[x, v] - E[x, q]; b = d(q, p) - E[x, q]
                    ga = ge(a, 2); gb = ge(b, 3)
                    m.Add(a - d(x, p) + b - (2 - adj) >= 0).OnlyEnforceIf([c for c in (ga.Not(), gb.Not(), inp(x, p), used[x]) if c is not True])
    # twins
    for i, x in X.items():
        for j in C: m.Add(E[x, j] == (1 if j in ((i - 1) % L, i, (i + 1) % L) else 0))
        m.Add(club[x] == 1)
        if 'pure' in opts: m.Add(extras(x) == 0)
        if 'xnamed' in opts: m.Add(U[x, 2] == 0)            # every further P3-neighbour of a twin lies in a named component
        if 't2' in opts:
            pure = lit(extras(x), 0); z, z2 = C[(i - 1) % L], C[(i + 1) % L]
            for p in (0, 1):
                for k in O:
                    if k == x: continue
                    mate = [pure, inp(x, p), N[x, k, p]]
                    imp(mate + [E[z, k], E[z2, k]], [])
                    for za, zb in ((z, z2), (z2, z)):
                        cond = mate + [E[zb, k]]
                        for i1 in O:
                            if i1 in (x, k): continue
                            ci = cond + [N[za, i1, p]]
                            imp(ci, [club[i1]]); imp(ci, [E[zb, i1].Not()])
                            for i2 in O:
                                if i2 <= i1 or i2 in (x, k): continue
                                imp(ci + [N[za, i2, p]], [E[i1, i2]])
    if 'nb' in opts:
        # hypothesis: every twin has a mate that is NOT a blocker, i.e. a mate k whose neighbours on Z = D - c_i are
        # none, or exactly the two ends z, z' (README: a blocker keeps the twin out under rule R1)
        for i, x in X.items():
            z, z2 = (i - 1) % L, (i + 1) % L; alts = []
            for k in O:
                if k == x: continue
                for p in (0, 1):
                    for both in (0, 1):
                        t = m.NewBoolVar('')
                        m.AddBoolAnd([inp(x, p), N[x, k, p]] + [(E[k, c] if both else E[k, c].Not()) if c in (z, z2) else E[k, c].Not() for c in C if c != i]).OnlyEnforceIf(t)
                        alts.append(t)
            m.AddBoolOr(alts)
    if 'tt' in opts:
        # Adjacent-twins Lemma (ADJACENT.md): twins of consecutive cycle vertices are adjacent, unless together they
        # have at least two P3-neighbours off D (which could lie in one component at odd distance)
        for i in X:
            if i + 1 in X:
                far = ge(extras(X[i]) + extras(X[i + 1]), 2)
                m.AddBoolOr([E[X[i], X[i + 1]], far])
    if 'no23' in opts and 2 in X and 3 in X: m.Add(E[X[2], X[3]] == 0)      # hypothesis: x_2, x_3 are not club-mates
    if 'ent' in opts:                                # c_0 entered under S3F from part index 0
        m.Add(d(0, 0) == 3); m.Add(d(0, 1) == 4)
    else:
        if 0 not in X.values(): pass
    # symmetry: twin of c_1 in part index 0 unless ent fixes the parts
    if 'ent' not in opts and 1 in X: m.Add(B[X[1]] == 0)
    return m, dict(E=E, B=B, U=U, M=M + nsx, M3=M, SX=SX, L=L, used=used, club=club, X=X, d=d, ge=ge, inp=inp, N=N, FIX=FIX, m_imp=imp, full=full)

def solve(m, Xv, tl=600, workers=2):
    s = cp_model.CpSolver(); s.parameters.max_time_in_seconds = tl; s.parameters.num_workers = workers
    r = s.Solve(m); name = s.StatusName(r)
    if name not in ('OPTIMAL', 'FEASIBLE'): return name, None
    M, L = Xv['M'], Xv['L']
    usedv = [True if Xv['used'][i] is True else bool(s.Value(Xv['used'][i])) for i in range(M)]
    part = [2 if (i < L or i in Xv['SX']) else int(s.Value(Xv['B'][i])) for i in range(M)]
    edges = [(i, k) for i in range(M) for k in range(i + 1, M) if s.Value(Xv['E'][i, k])]
    U = [[s.Value(Xv['U'][i, p]) for p in range(3)] for i in range(M)]
    club = [None if (i < L or i in Xv['SX']) else bool(s.Value(Xv['club'][i])) for i in range(M)]
    return 'SAT', dict(L=L, M=M, SX=list(Xv['SX']), used=usedv, part=part, edges=edges, U=U, club=club, twins={str(k): v for k, v in Xv['X'].items()})

def bad_sets(w, limit=150):
    G = nx.Graph(); G.add_nodes_from(i for i in range(w['M']) if w['used'][i]); G.add_edges_from(w['edges'])
    out = [sorted(c)[:6] for c in nx.find_cliques(G) if len(c) >= 6]
    return out + cat.find_all(G, 6, 9, limit)

if __name__ == '__main__':
    a = dict(x.split('=') for x in sys.argv[1:])
    opts = tuple(a['OPTS'].split(',')) if a.get('OPTS') else ()
    L = int(a.get('L', 5)); tw = [int(x) for x in a['TW'].split(',')] if a.get('TW') else None
    load_cat()
    m, Xv = build(L=L, M=int(a.get('M', 30)), opts=opts, tw=tw); E = Xv['E']; ng = 0; t0 = time.time()
    for rnd in range(int(a.get('ROUNDS', 60))):
        r, w = solve(m, Xv, tl=float(a.get('TL', 600)))
        if not w: print('round', rnd, r, 'nogoods', ng, f'{time.time()-t0:.0f}s', a, flush=True); break
        bad = [] if 'nocat' in opts else bad_sets(w)
        print('round', rnd, 'SAT; used', sum(w['used']), 'reducible/K6 sets', len(bad), 'nogoods', ng, f'{time.time()-t0:.0f}s', flush=True)
        if not bad:
            json.dump(w, open(a.get('OUT', 'twinall_wit.json'), 'w')); print('CLEAN witness written', a, flush=True); break
        es = set(map(tuple, w['edges']))
        for S in bad:
            m.AddBoolOr([E[i, k].Not() if (i, k) in es else E[i, k] for i, k in itertools.combinations(sorted(S), 2)]); ng += 1
