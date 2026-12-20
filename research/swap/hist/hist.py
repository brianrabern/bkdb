"""hist.py: several moments of one named graph, linked by moves (size-first partitions).

One graph on M named vertices (plus unnamed neighbours, kept as counts). A scenario lists designated vertices, fixed
edges and a sequence of MOMENTS. A moment is a (3,3,2) partition of the same graph: every designated vertex has a
part (0, 1 = the two 3-parts, 2 = the bipartite part P3) or is the uncoloured vertex, and the active component is
named (a K4 in a 3-part or an odd cycle in P3). Free pool vertices are 3-part vertices that never move; anything
else that happens between two moments is absorbed by the unnamed counts U[i, part, moment]: between consecutive
moments an unnamed neighbour may change part, but each at most once over the whole history (every vertex moves at
most once). So skipping moves between moments is sound.

Added 2026-12-19: tie closure (tie_fact, tie_view: after an exchange that keeps sizes and sigma, Lemma 4 and the
exchange checks apply again), Lemma C1 and "joined to the K3" as model facts, hidden floats as movers in exchanges,
ghosts (designated floats that may be absent), an option to forbid K6 on all 6-sets at once (HIST_K6=1).

A designated vertex may be a FLOAT at a moment (part '?'): the solver chooses whether it lies in part 0, in part 1
or is hidden in P3 (in a component none of whose vertices is listed). A hidden float counts as a P3-neighbour and is
treated in the exchange check like an unnamed P3-neighbour. Scenarios link the moments of a float with traj().

Every component of P3 that contains a named vertex is closed: all its vertices are designated. This makes the
exchange check exact (see ../twinall/ADJACENT.md section 1 and ../twinall/xch.py).

Facts imposed at every moment (each holds for every size-first partition; sources in ../twinall/README.md):
  act   the active component is a K4 / odd cycle and a full component; any of its vertices may be the uncoloured one
        ("view"); in each view the uncoloured vertex has >= 3, 3, 2 neighbours in the three parts
  L4    uncoloured vertex with exactly 3 neighbours in another 3-part: they form a K3 full component;
        with exactly 2 neighbours in P3 (active part not P3): they are the two ends of an even path component
  6a/5a uncoloured vertex and K3 full components of another 3-part
  F6    non-active 3-part vertex: at least 3 neighbours in the other 3-part, or at least as many as in its own
  S     Lemma S in every view of an active cycle
  X     no admissible exchange enlarges P3 (exact on the named part, CEGAR), which includes C1
  cat   no K6 and no induced d1-AT catalogue graph among named vertices (CEGAR)
plus whatever the scenario asserts (S3F at a K4 that sends into P3, etc.).

UNSAT is sound for every pool size M: no fact requires a neighbour to be named.
"""
import sys, os, json, time, itertools, networkx as nx
from ortools.sat.python import cp_model
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, '..', 'twinall'))
import twinall, xch
R = (3, 3, 2)
OFF = set(os.environ.get('HIST_OFF', '').split(','))        # switch fact groups off (to find which ones a result needs)
CONSEC = os.environ.get('HIST_CONSEC', '0') == '1'

EAGERK6 = os.environ.get('HIST_K6', '0') == '1'
VMDEPTH = int(os.environ.get('HIST_VM', 1))               # virtual 3-part moves followed in a row (0: none)
TIEDEPTH = int(os.environ.get('HIST_TIEDEPTH', 1))     # how many tie exchanges in a row are followed
def odd_cycle(vs, adj):
    """an odd cycle of the graph induced on vs (list of vertices in order), or None"""
    vs = set(vs); col = {}; par = {}
    for s0 in vs:
        if s0 in col: continue
        col[s0] = 0; par[s0] = None; q = [s0]
        while q:
            a = q.pop(0)
            for b in adj[a]:
                if b not in vs: continue
                if b not in col: col[b] = 1 - col[a]; par[b] = a; q.append(b)
                elif col[b] == col[a]:
                    pa, pb = [a], [b]
                    while par[pa[-1]] is not None: pa.append(par[pa[-1]])
                    while par[pb[-1]] is not None: pb.append(par[pb[-1]])
                    sa = set(pa); j = next(i_ for i_, x in enumerate(pb) if x in sa); l = pb[j]
                    return pa[:pa.index(l) + 1] + pb[:j][::-1]
    return None
class Hist:
    def __init__(self, names, M, ghosts=()):
        self.m = m = cp_model.CpModel(); self.names = list(names); self.ix = {n: i for i, n in enumerate(names)}
        self.nd = nd = len(names); self.M = M; self.V = V = range(M); self.D = range(nd)
        self.E = {}
        for i in V:
            for k in V:
                if i < k: self.E[i, k] = self.E[k, i] = m.NewBoolVar(f'e{i}_{k}')
        self.free = list(range(nd, M))
        self.B = {k: m.NewBoolVar(f'b{k}') for k in self.free}
        self.used = {k: m.NewBoolVar(f'used{k}') for k in self.free}
        for a, b in zip(self.free, self.free[1:]): m.AddImplication(self.used[b], self.used[a])
        key = {k: (1 << nd) * self.B[k] + sum((1 << i) * self.E[k, i] for i in self.D) for k in self.free}
        for a, b in zip(self.free, self.free[1:]): m.Add(key[a] >= key[b]).OnlyEnforceIf(self.used[b])
        for k in self.free:
            for i in V:
                if i != k: m.AddImplication(self.E[i, k], self.used[k])
            m.AddBoolOr([self.used[k].Not()] + [self.E[k, i] for i in self.D])
        self.N = {}
        for i in V:
            for k in self.free:
                if i == k: continue
                for p in (0, 1):
                    n = m.NewBoolVar(''); l = self.B[k] if p else self.B[k].Not()
                    m.AddBoolAnd([self.E[i, k], l]).OnlyEnforceIf(n); m.AddBoolOr([self.E[i, k].Not(), l.Not(), n]); self.N[i, k, p] = n
        self.SP = {}                                   # two free vertices adjacent and in the same part
        for a in self.free:
            for b in self.free:
                if a < b:
                    s = m.NewBoolVar(''); eq = m.NewBoolVar('')
                    m.Add(self.B[a] == self.B[b]).OnlyEnforceIf(eq); m.Add(self.B[a] != self.B[b]).OnlyEnforceIf(eq.Not())
                    m.AddBoolAnd([self.E[a, b], eq]).OnlyEnforceIf(s); m.AddBoolOr([self.E[a, b].Not(), eq.Not(), s]); self.SP[a, b] = self.SP[b, a] = s
        # ghosts: designated floats that stand for "some further vertex of G"; a ghost may be absent (then it has no
        # edges and lies in no part), so a scenario may ask that all neighbours of a vertex be named without fixing how many
        # of them are new vertices
        # `ghosts` is a list of names (one kind) or a list of lists (several kinds).  Only ghosts of ONE kind are
        # interchangeable; ordering them across kinds is unsound (referee report 6 K2, finding 1).
        kinds = [list(k) for k in ghosts] if ghosts and not isinstance(ghosts[0], str) else ([list(ghosts)] if ghosts else [])
        self.present = {self.ix[g]: m.NewBoolVar(f'present_{g}') for k in kinds for g in k}; gl = sorted(self.present)
        core = [i for i in self.D if i not in self.present]
        for k in kinds:
            kl = sorted(self.ix[g] for g in k)
            for a, b in zip(kl, kl[1:]): m.AddImplication(self.present[b], self.present[a])
            if len(kl) > 1:                             # order the ghosts of one kind by their neighbours among the roles
                gk = {g: sum((1 << j) * self.E[g, i] for j, i in enumerate(core)) for g in kl}
                for a, b in zip(kl, kl[1:]): m.Add(gk[a] >= gk[b])
        for g in gl:
            for i in V:
                if i != g: m.AddImplication(self.E[i, g], self.present[g])
        self.UT = {i: m.NewIntVar(0, 9, f'ut{i}') for i in V}
        for i in V:
            deg = sum(self.E[i, k] for k in V if k != i) + self.UT[i]
            m.Add(deg <= 9)
            if i in self.present: m.Add(deg >= 8).OnlyEnforceIf(self.present[i]); m.Add(self.UT[i] == 0).OnlyEnforceIf(self.present[i].Not())
            elif i < nd: m.Add(deg >= 8)
            else: m.Add(deg >= 8).OnlyEnforceIf(self.used[i]); m.Add(self.UT[i] == 0).OnlyEnforceIf(self.used[i].Not())
        self.states = []; self.U = {}; self.W = {}; self.CL = {}; self._re = {}
        self.FP = {}; self._nf = {}; self._spf = {}      # floats: designated vertices whose part at a moment is left to the solver
    # ---- helpers
    def ge(self, e, k):
        b = self.m.NewBoolVar(''); self.m.Add(e >= k).OnlyEnforceIf(b); self.m.Add(e <= k - 1).OnlyEnforceIf(b.Not()); return b
    def eq(self, e, k):
        b = self.m.NewBoolVar(''); self.m.Add(e == k).OnlyEnforceIf(b); self.m.Add(e != k).OnlyEnforceIf(b.Not()); return b
    def imp(self, conds, concl):
        if any(c is False for c in conds) or any(c is True for c in concl): return
        self.m.AddBoolOr([c.Not() for c in conds if c is not True] + [c for c in concl if c is not False])
    def edge(self, a, b, val=1):
        if val is not None: self.m.Add(self.E[self.ix[a], self.ix[b]] == val)
    def clique(self, vs):
        for a, b in itertools.combinations(vs, 2): self.edge(a, b, 1)
    def nf(self, i, k, p, t):
        """literal: the float k is a neighbour of i and lies in part p at moment t (p = 2: hidden in P3)"""
        key = (i, k, p, t)
        if key not in self._nf:
            n = self.m.NewBoolVar(''); l = self.FP[k, t][p]
            self.m.AddBoolAnd([self.E[i, k], l]).OnlyEnforceIf(n); self.m.AddBoolOr([self.E[i, k].Not(), l.Not(), n]); self._nf[key] = n
        return self._nf[key]
    def inpart(self, vw, k, p):
        """True/False/literal: k lies in the 3-part p in this view"""
        if k >= self.nd: return self.B[k] if p else self.B[k].Not()
        pv = vw['part'].get(k)
        return self.FP[k, vw['t']][p] if pv == '?' else pv == p
    def spf(self, vw, k, j):
        """literal: k, j adjacent and in the same 3-part, at least one of them a float"""
        t = vw['t']; key = (min(k, j), max(k, j), t)
        if key not in self._spf:
            alts = []
            for p in (0, 1):
                a, b = self.inpart(vw, k, p), self.inpart(vw, j, p)
                if a is False or b is False: continue
                ls = [x for x in (a, b) if x is not True]; c = self.m.NewBoolVar('')
                self.m.AddBoolAnd(ls).OnlyEnforceIf(c); self.m.AddBoolOr([x.Not() for x in ls] + [c]); alts.append(c)
            s = self.m.NewBoolVar('')
            if alts:
                o = self.m.NewBoolVar(''); self.m.AddBoolOr(alts).OnlyEnforceIf(o)
                for c in alts: self.m.AddImplication(c, o)
                self.m.AddBoolAnd([self.E[k, j], o]).OnlyEnforceIf(s); self.m.AddBoolOr([self.E[k, j].Not(), o.Not(), s])
            else: self.m.Add(s == 0)
            self._spf[key] = s
        return self._spf[key]
    def floats(self, vw): return [k for k in self.D if vw['part'].get(k) == '?']
    def adjp(self, vw, i, k, p):
        """literal: k is a neighbour of i lying in part p in this view (True/False/BoolVar)"""
        if k < self.nd and vw['part'].get(k) == '?': return self.nf(i, k, p, vw['t'])
        if k < self.nd: return self.E[i, k] if vw['part'].get(k) == p else False
        return self.N[i, k, p] if p < 2 else False
    def d(self, vw, i, p):
        """number of neighbours of i in part p in this view (the uncoloured vertex is in no part)"""
        terms = [self.E[i, k] for k in self.D if k != i and vw['part'].get(k) == p]
        terms += [self.nf(i, k, p, vw['t']) for k in self.D if k != i and vw['part'].get(k) == '?']
        if p < 2: terms += [self.N[i, k, p] for k in self.free if k != i]
        return sum(terms) + self.U[i, p, vw['t']]
    def dminus(self, vw, i, p, IN):
        """neighbours of i in part p once the vertices IN are removed"""
        e = self.d(vw, i, p)
        for k in IN:
            l = self.adjp(vw, i, k, p)
            if l is not False: e = e - l
        return e
    def partof(self, vw, k, p):
        if k < self.nd and vw['part'].get(k) == '?': return self.FP[k, vw['t']][p] if p < 2 else False
        if k < self.nd: return vw['part'].get(k) == p
        return (self.B[k] if p else self.B[k].Not()) if p < 2 else False
    def samepart(self, vw, k, j):
        """literal: j is a neighbour of k in k's own 3-part (both 3-part vertices in this view)"""
        if (k < self.nd and vw['part'].get(k) == '?') or (j < self.nd and vw['part'].get(j) == '?'): return self.spf(vw, k, j)
        if k < self.nd and j < self.nd: return self.E[k, j] if vw['part'].get(k) == vw['part'].get(j) and vw['part'].get(k) in (0, 1) else False
        if k < self.nd: return self.N[k, j, vw['part'][k]] if vw['part'].get(k) in (0, 1) else False
        if j < self.nd: return self.N[j, k, vw['part'][j]] if vw['part'].get(j) in (0, 1) else False
        return self.SP[k, j]
    def traj(self, name, um=None, at=None):
        """A float moves at most once over the history. um (literal or bool): the vertex is unmoved at moment `at`
        (then its part does not change before `at`); if it has moved by `at`, its part does not change afterwards."""
        k = self.ix[name]; m = self.m; seq = []
        for st in self.states:
            if seq and st['part'] == seq[-1][1]['part'] and st['unc'] == seq[-1][1]['unc']: continue
            seq.append((st['t'], st))
        def lit(st, p):
            pv = st['part'].get(k)
            if pv == '?': return self.FP[k, st['t']][p]
            if pv is None: pv = st['apart']                       # the uncoloured vertex: counted in the active part
            return pv == p
        chs = []
        for (t1, s1), (t2, s2) in zip(seq, seq[1:]):
            ch = m.NewBoolVar('')
            for p in range(3):
                a, b = lit(s1, p), lit(s2, p)
                if a is False or b is True: continue
                m.AddBoolOr(([] if a is True else [a.Not()]) + ([] if b is False else [b]) + [ch])
            chs.append((t1, t2, ch))
        m.Add(sum(c for _, _, c in chs) <= 1)
        if at is not None:
            ta = [s_['t'] for s_ in self.states if s_['name'] == at][0]
            for t1, t2, ch in chs:
                if t2 <= ta:
                    if um is True: m.Add(ch == 0)
                    elif um is not False: m.AddImplication(um, ch.Not())
                if t1 >= ta:
                    if um is False: m.Add(ch == 0)
                    elif um is not True: m.AddImplication(um.Not(), ch.Not())
        return chs
    # ---- moments
    def state(self, name, part, unc, active, kind, comps=(), cyc=None, apart=None, same=None, consec=None):
        # consec (True or a literal): this partition follows the previous one by a single move of a designated vertex,
        # so no unnamed neighbour changes part and every float keeps its part
        # same: name of an earlier moment with the identical partition (another home of the same uncoloured vertex)
        m = self.m; t = len(self.states); ix = self.ix
        st = dict(name=name, t=t, part={ix[k]: v for k, v in part.items()}, unc=ix[unc], active=[ix[a] for a in active], kind=kind,
                  comps=[[ix[a] for a in c] for c in comps], cyc=[ix[a] for a in cyc] if cyc else None, apart=2 if kind == 'cyc' else apart)
        assert set(st['part']) | {st['unc']} == set(self.D) and st['unc'] not in st['part'], name
        prev = self.states[-1] if self.states else None
        t0 = [s_['t'] for s_ in self.states if s_['name'] == same][0] if same else None
        if same: assert self.states[t0]['part'] == st['part'] and self.states[t0]['unc'] == st['unc'], 'same= needs the identical partition'
        for k in self.D:
            if st['part'].get(k) == '?':
                if same: self.FP[k, t] = self.FP[k, t0]
                else:
                    self.FP[k, t] = [m.NewBoolVar(f'fp{k}_{t}_{p}') for p in range(3)]
                    if k in self.present: m.Add(sum(self.FP[k, t]) == self.present[k])
                    else: m.AddExactlyOne(self.FP[k, t])
        st['fl'] = [k for k in self.D if st['part'].get(k) == '?']
        for f in st['fl']:                                  # all float literals exist before the first solve (add_nogood evaluates them)
            for i in self.V:
                if i != f:
                    for p in range(3): self.nf(i, f, p, t)
        for i in self.V:
            if same:
                for p in range(3): self.U[i, p, t] = self.U[i, p, t0]; self.W[i, p, t] = self.W[i, p, t0]
                continue
            for p in range(3):
                self.U[i, p, t] = m.NewIntVar(0, 9, ''); self.W[i, p, t] = m.NewIntVar(0, 9, '')     # W: of these, still unmoved
            m.Add(sum(self.U[i, p, t] for p in range(3)) == self.UT[i])
            if prev is None:
                for p in range(3): m.Add(self.W[i, p, t] <= self.U[i, p, t])
            else:                                                  # every unnamed neighbour changes part at most once
                tp = prev['t']; F = {(p, q): m.NewIntVar(0, 0 if (CONSEC or consec is True) else 9, '') for p in range(3) for q in range(3) if p != q}   # CONSEC: consecutive moments, no unnamed vertex moves
                if consec is not None and consec is not True:
                    for f_ in F.values(): m.Add(f_ == 0).OnlyEnforceIf(consec)
                for p in range(3):
                    out_ = sum(F[p, q] for q in range(3) if q != p); in_ = sum(F[q, p] for q in range(3) if q != p)
                    m.Add(out_ <= self.W[i, p, tp])
                    m.Add(self.U[i, p, t] == self.U[i, p, tp] - out_ + in_)
                    m.Add(self.W[i, p, t] == self.W[i, p, tp] - out_)
        if consec is not None and prev is not None and not same:
            for k in self.D:
                a_, b_ = prev['part'].get(k), st['part'].get(k)
                if a_ != '?' and b_ != '?': continue
                for p in range(3):
                    la = self.FP[k, prev['t']][p] if a_ == '?' else (a_ == p); lb = self.FP[k, t][p] if b_ == '?' else (b_ == p)
                    if a_ is None or b_ is None: continue                      # the uncoloured vertex of either partition is a fixed mover
                    if la is True: c = m.Add(lb == 1)
                    elif la is False: c = m.Add(lb == 0)
                    elif lb is True: c = m.Add(la == 1)
                    elif lb is False: c = m.Add(la == 0)
                    else: c = m.Add(la == lb)
                    if consec is not True: c.OnlyEnforceIf(consec)
        self.states.append(st); base = self.views(st)[0]
        if kind == 'K4':                                           # the active K4 is a clique
            for a, b in itertools.combinations(st['active'], 2): m.Add(self.E[a, b] == 1)
        # closed P3 components: fixed edges inside, nothing else in P3
        allc = st['comps'] + ([st['cyc']] if st['cyc'] else [])
        s3 = [k for k in self.D if st['part'].get(k) == 2] + ([st['unc']] if kind == 'cyc' else [])
        assert sorted(s3) == sorted(x for c in allc for x in c), (name, 'P3 vertices must be listed in comps/cyc')
        where = {x: (ci, j) for ci, c in enumerate(allc) for j, x in enumerate(c)}
        for a, b in itertools.combinations(s3, 2):
            (ca, ja), (cb, jb) = where[a], where[b]; n = len(allc[ca])
            adj = ca == cb and (abs(ja - jb) == 1 or (st['cyc'] and ca == len(allc) - 1 and abs(ja - jb) == n - 1))
            m.Add(self.E[a, b] == (1 if adj else 0))
        for a in s3:
            m.Add(self.U[a, 2, t] == 0)
            for f in st['fl']: m.AddBoolOr([self.E[a, f].Not(), self.FP[f, t][2].Not()])   # a hidden float lies in another component
        # clubs (K3 full components of a 3-part) among non-active 3-part vertices
        three = [k for k in self.V if (k >= self.nd or st['part'].get(k) in (0, 1, '?')) and k not in st['active']]
        for k in three: self.CL[k, t] = m.NewBoolVar('')
        for k in three:
            for p in (0, 1):
                inp = self.partof(base, k, p)
                if inp is False: continue
                c0 = [self.CL[k, t]] + ([] if inp is True else [inp])
                m.Add(self.d(base, k, p) == 2).OnlyEnforceIf(c0)
                oth = [j for j in three if j != k]
                for j in oth:
                    sj = self.samepart(base, k, j)
                    if sj is False: continue
                    self.imp(c0 + [sj], [self.CL[j, t]])
                    for j2 in oth:
                        if j2 <= j: continue
                        s2 = self.samepart(base, k, j2)
                        if s2 is not False: self.imp(c0 + [sj, s2], [self.E[j, j2]])
                # F6 between the 3-parts
                if 'F6' in OFF: continue
                q = 1 - p; g1 = self.ge(self.d(base, k, q), 3); g2 = m.NewBoolVar('')
                m.Add(self.d(base, k, q) >= self.d(base, k, p)).OnlyEnforceIf(g2)
                self.imp(([] if inp is True else [inp]) + ([self.used[k]] if k >= self.nd else []), [g1, g2])
        st['three'] = three
        if kind == 'K4' and 'F6' not in OFF and 'F6v' not in OFF:      # F6 in the other views of the active K4 (each is a partition of its own)
            for vw in self.views(st)[1:]:
                for k in three:
                    for p in (0, 1):
                        inp = self.partof(vw, k, p)
                        if inp is False: continue
                        g1 = self.ge(self.d(vw, k, 1 - p), 3); g2 = m.NewBoolVar('')
                        m.Add(self.d(vw, k, 1 - p) >= self.d(vw, k, p)).OnlyEnforceIf(g2)
                        self.imp(([] if inp is True else [inp]) + ([self.used[k]] if k >= self.nd else []), [g1, g2])
        for vw in self.views(st):
            self.active_facts(vw)
            if 'C1' not in OFF: self.c1_facts(vw)
        return st
    def c1_facts(self, vw):
        """Lemma C1 (size-first) in the model: a vertex x of a 3-part cannot be added to P3, so it has two neighbours at
        odd distance in one component of P3: two such vertices of a named component, or at least two P3-neighbours
        outside the named components. (The exchange check finds the same thing one witness at a time.)"""
        m = self.m; st = vw['st']; t = st['t']
        for x in st['three']:
            cond = []
            if x >= self.nd: cond = [self.used[x]]
            elif vw['part'].get(x) == '?': cond = [self.FP[x, t][2].Not()] + ([self.present[x]] if x in self.present else [])
            unk = self.U[x, 2, t] + sum(self.nf(x, f, 2, t) for f in st['fl'] if f != x)
            alts = [self.ge(unk, 2)]
            for c in vw['comps']:
                for i in range(len(c)):
                    for j in range(i + 1, len(c), 2):
                        b = m.NewBoolVar(''); m.AddBoolAnd([self.E[x, c[i]], self.E[x, c[j]]]).OnlyEnforceIf(b); alts.append(b)
            self.imp(cond, alts)
    def views(self, st):
        out = []
        for a in [st['unc']] + [x for x in st['active'] if x != st['unc']]:
            part = dict(st['part'])
            if a != st['unc']: part[st['unc']] = st['apart']; del part[a]
            comps = list(st['comps'])
            if st['kind'] == 'cyc':
                c = st['cyc']; j = c.index(a); comps.append(c[j + 1:] + c[:j])
            out.append(dict(t=st['t'], unc=a, part=part, comps=comps, st=st))
        return out
    def active_facts(self, vw):
        m = self.m; a = vw['unc']; st = vw['st']; t = st['t']; ap = st['apart']
        m.Add(self.d(vw, a, ap) == R[ap])
        ends = {}
        for c in vw['comps']:
            if len(c) % 2 == 0: ends[c[0]] = c[-1]; ends[c[-1]] = c[0]
        for q in range(3):
            if q == ap: continue
            m.Add(self.d(vw, a, q) >= R[q])
            if q == 2:
                e2 = self.eq(self.d(vw, a, 2), 2)
                for s in self.D:
                    if vw['part'].get(s) != 2: continue
                    if s in ends: self.imp([e2, self.E[a, s]], [self.E[a, ends[s]]])
                    else: self.imp([e2, self.E[a, s]], [])
                continue
            e3 = self.eq(self.d(vw, a, q), 3); e4 = self.eq(self.d(vw, a, q), 4)
            cand = [k for k in st['three'] if self.adjp(vw, a, k, q) is not False]
            for k in cand:
                ak = self.adjp(vw, a, k, q)
                self.imp([e3, ak], [self.CL[k, t]])
                if 'L4c' not in OFF:                 # the three neighbours are a whole K3 component: a is joined to k's component
                    for j in st['three']:
                        if j == k: continue
                        sj = self.samepart(vw, k, j)
                        if sj is False: continue
                        aj = self.adjp(vw, a, j, q)
                        self.imp([e3, ak, sj], [] if aj is False else [aj])
                    c_ = [e3] + ([] if ak is True else [ak])     # ... and k's unnamed neighbours there are a's
                    m.Add(self.U[k, q, t] == self.U[a, q, t]).OnlyEnforceIf(c_)
                for k2 in cand:
                    if k2 <= k: continue
                    ak2 = self.adjp(vw, a, k2, q)
                    self.imp([e3, ak, ak2], [self.E[k, k2]])
                    # 5a
                    alts = []; strong = []
                    for x_ in (k, k2):
                        alts.append(self.ge(self.U[x_, q, t], 1)); mine = []
                        for j in cand:
                            if j in (k, k2): continue
                            sj = self.samepart(vw, x_, j); aj = self.adjp(vw, a, j, q)
                            if sj is False or aj is False: continue
                            tt = m.NewBoolVar(''); m.AddBoolAnd([sj, aj]).OnlyEnforceIf(tt); alts.append(tt)
                            m.AddBoolOr([sj.Not(), aj.Not(), tt]); mine.append(tt)
                        # component form of Lemma 5(a): with 4 neighbours, three lie in one component T with T + a not
                        # 3-colourable; of two neighbours in different K3 clubs one club is T, so a is joined to it
                        strong.append(self.ge(sum(mine) + self.U[a, q, t], 2))
                    if '5a' not in OFF: self.imp([e4, ak, ak2, self.CL[k, t], self.CL[k2, t], self.E[k, k2].Not()], alts)
                    if '5a' not in OFF and '5c' not in OFF: self.imp([e4, ak, ak2, self.CL[k, t], self.CL[k2, t], self.E[k, k2].Not()], strong)
                # 6a
                for j in st['three']:
                    if j == k: continue
                    sj = self.samepart(vw, k, j)
                    if sj is False: continue
                    for j2 in st['three']:
                        if j2 <= j or j2 == k: continue
                        s2 = self.samepart(vw, k, j2)
                        if s2 is False: continue
                        for x1, x2, x3 in ((k, j, j2), (k, j2, j), (j, j2, k)):
                            l1, l2, l3 = self.adjp(vw, a, x1, q), self.adjp(vw, a, x2, q), self.adjp(vw, a, x3, q)
                            if l1 is False or l2 is False: continue
                            if '6a' not in OFF and '6a@' + st['name'] not in OFF: self.imp([self.CL[k, t], sj, s2, l1, l2], [l3])
        if st['kind'] == 'cyc' and 'S' not in OFF:                 # Lemma S, v = a
            for x in st['three']:
                for p in (0, 1):
                    inp = self.partof(vw, x, p)
                    if inp is False: continue
                    for qv in st['cyc']:
                        if qv == a: continue
                        dq3 = sum(1 for s in st['cyc'] if s != a and s != qv and abs(st['cyc'].index(s) - st['cyc'].index(qv)) in (1, len(st['cyc']) - 1))
                        aa = self.d(vw, x, 2) - self.E[x, qv]; bq = self.adjp(vw, qv, x, p); bb = self.d(vw, qv, p) - (bq if bq is not False else 0)
                        ga = self.ge(aa, 2); gb = self.ge(bb, 3)
                        conds = [ga.Not(), gb.Not()] + ([] if inp is True else [inp]) + ([self.used[x]] if x >= self.nd else [])
                        m.Add(aa - self.d(vw, x, p) + bb - dq3 >= 0).OnlyEnforceIf(conds)
    # ---- solving
    def solve(self, tl=600):
        s = cp_model.CpSolver(); s.parameters.max_time_in_seconds = tl; s.parameters.num_workers = 2
        r = s.Solve(self.m); nm = s.StatusName(r); self._s = s
        if nm not in ('OPTIMAL', 'FEASIBLE'): return nm, None
        used = [bool(s.Value(self.present[k])) if k in self.present else True for k in self.D] + [bool(s.Value(self.used[k])) for k in self.free]
        return 'SAT', dict(used=used, B={k: int(s.Value(self.B[k])) for k in self.free},
                           edges=[(i, k) for i in self.V for k in self.V if i < k and s.Value(self.E[i, k])],
                           U={(i, p, t): s.Value(self.U[i, p, t]) for (i, p, t) in self.U},
                           F={(k, t): ([p for p in range(3) if s.Value(self.FP[k, t][p])] + [None])[0] for (k, t) in self.FP})
    def wpart(self, vw, w, k):
        if k >= self.nd: return w['B'][k]
        pv = vw['part'].get(k)
        return w['F'][k, vw['t']] if pv == '?' else pv
    def ueff(self, vw, w, adj, p):
        """P3-neighbours of p outside the named components: unnamed ones and hidden floats"""
        t = vw['t']
        return w['U'][p, 2, t] + sum(1 for f in self.floats(vw) if f != p and f in adj[p] and w['F'][f, t] == 2)
    def view_violations(self, vw, w, adj, kmax, limit):
        nd = self.nd; t = vw['t']; unc = vw['unc']
        part = lambda k: self.wpart(vw, w, k)
        S3 = [k for k in self.D if vw['part'].get(k) == 2]
        UE = {k: self.ueff(vw, w, adj, k) for k in self.V}
        UE0 = UE; HID = [f for f in self.floats(vw) if w['used'][f] and w['F'][f, t] == 2] if 'hid' not in OFF else []
        def d3(o, P): return sum(1 for k in adj[o] if k != unc and part(k) == P) + w['U'][o, P, t]
        out = []
        for k in range(0, kmax + 1):
            for OUT in itertools.combinations(S3 + HID, k):       # OUT may contain floats hidden in P3: removing them is always safe
                base = set(S3) - set(OUT); oh = [f for f in OUT if f in HID]
                UE = {p: UE0[p] - sum(1 for f in oh if f in adj[p]) for p in self.V} if oh else UE0
                outside = [k_ for k_ in self.V if k_ != unc and w['used'][k_] and part(k_) in (0, 1) and UE[k_] <= 1]
                for with_y in (True, False):
                    b0 = base | ({unc} if with_y else set())
                    if not xch.bipartite(b0, adj): continue
                    uy = UE[unc] if with_y else 0                    # unnamed P3-neighbours of the uncoloured vertex
                    if uy > 1: continue
                    if with_y and k == 0:                    # the uncoloured vertex fits into P3: a proper 8-colouring
                        out.append(dict(vw=vw, OUT=[], with_y=True, IN=[], place=[])); continue
                    if with_y and 'col' not in OFF:          # ... or fits once OUT has been re-homed: also an 8-colouring
                        hit = False
                        for order in itertools.permutations(OUT):
                            for parts in itertools.product((0, 1), repeat=k):
                                info = []
                                for idx, (o, P) in enumerate(zip(order, parts)):
                                    add = [o2 for o2, P2 in zip(order[:idx], parts[:idx]) if P2 == P and o2 in adj[o]]
                                    if d3(o, P) + len(add) > 2: break
                                    info.append((o, P, len(add)))
                                else:
                                    out.append(dict(vw=vw, OUT=list(OUT), with_y=True, IN=[], place=info)); hit = True; break
                            if hit: break
                        if hit:
                            if len(out) >= limit: return out
                            continue
                    cand = [p for p in outside if xch.bipartite(b0 | {p}, adj)]
                    need = k + 1 - (1 if with_y else 0)
                    for INo in itertools.combinations(cand, need):
                        if uy + sum(UE[p] for p in INo) > 1: continue
                        if not xch.bipartite(b0 | set(INo), adj): continue
                        done = False
                        for uncn in (list(OUT) if with_y else [None]):
                            placed = [o for o in OUT if o != uncn]
                            for order in itertools.permutations(placed):
                                for parts in itertools.product((0, 1), repeat=len(order)):
                                    ok = True; info = []
                                    for idx, (o, P) in enumerate(zip(order, parts)):
                                        sub = [i for i in INo if part(i) == P and i in adj[o]]
                                        add = [o2 for o2, P2 in zip(order[:idx], parts[:idx]) if P2 == P and o2 in adj[o]]
                                        if d3(o, P) - len(sub) + len(add) > 2: ok = False; break
                                        info.append((o, P, len(add)))
                                    if ok: out.append(dict(vw=vw, OUT=list(OUT), with_y=with_y, IN=list(INo), place=info)); done = True; break
                                if done: break
                            if done: break
                        if len(out) >= limit: return out
        return out
    def add_nogood(self, v, w, es): self.m.AddBoolOr(self.nogood_lits(v, w, es))
    def nogood_lits(self, v, w, es):
        vw = v['vw']; t = vw['t']; unc = vw['unc']
        S3 = {k for k in self.D if vw['part'].get(k) == 2}
        new = (S3 - set(v['OUT'])) | set(v['IN']) | ({unc} if v['with_y'] else set())
        adj = {i: set() for i in new}
        for a, b in es:
            if a in new and b in new: adj[a].add(b); adj[b].add(a)
        col = {}
        for s0 in sorted(new):
            if s0 in col: continue
            col[s0] = 0; stk = [s0]
            while stk:
                a = stk.pop()
                for b in adj[a]:
                    if b not in col: col[b] = 1 - col[a]; stk.append(b)
        lits = []; movers = list(v['IN']) + ([unc] if v['with_y'] else [])
        for p in movers:
            for s in new:
                if s != p and col[s] == col[p] and not (s in movers and s < p): lits.append(self.E[p, s])
            key = ('gu', p, t, w['U'][p, 2, t] + 1)
            if key not in self._re: self._re[key] = self.ge(self.U[p, 2, t], w['U'][p, 2, t] + 1)
            lits.append(self._re[key])
            for f in self.floats(vw):                    # ... or a float that becomes a hidden P3-neighbour of the mover
                if f in v['OUT']: continue
                if f != p and not ((p, f) in es or (f, p) in es) or (f != p and w['F'][f, t] != 2): lits.append(self.nf(p, f, 2, t))
            if p < self.nd and vw['part'].get(p) == '?': lits.append(self.FP[p, t][2])      # the mover itself is a float: it may be hidden instead
            # the mover has to exist (referee report 7, errors A and A'): an absent ghost or an unused pool slot has no
            # edges and lies in no part, so without these literals the clause would assert that it exists
            if p >= self.nd: lits.append(self.used[p].Not())
            if p in self.present: lits.append(self.present[p].Not())
        for o in v['OUT']:                               # a float taken out of P3 has to be hidden there
            if o < self.nd and vw['part'].get(o) == '?': lits.append(self.FP[o, t][2].Not())
        for o, P, nadd in v['place']:
            key = ('pl', o, P, t, unc, tuple(v['IN']), nadd, vw.get('sig'))
            if key not in self._re:
                b = self.m.NewBoolVar(''); e = self.dminus(vw, o, P, v['IN'])
                self.m.Add(e <= 2 - nadd).OnlyEnforceIf(b); self.m.Add(e >= 3 - nadd).OnlyEnforceIf(b.Not()); self._re[key] = b
            lits.append(self._re[key].Not())
        # two vertices placed into the same 3-part that are not adjacent in the witness: the placement count of the
        # second does not see an edge between them unless both are fixed vertices of P3 in a base view (then the edge
        # is fixed by the model).  Referee report 7, error B.
        for (o, P, _), (o2, P2, _) in itertools.combinations(v['place'], 2):
            if P == P2 and (o, o2) not in es and (o2, o) not in es and not (vw['part'].get(o) == 2 and vw['part'].get(o2) == 2 and 'sig' not in vw):
                lits.append(self.E[o, o2])
        # in a derived view (after a tie exchange) the vertices that entered P3 have edges inside P3 that the model does
        # not fix; the exactness of the check rests on the non-edges of the witness there.  Referee report 7, error C.
        if 'sig' in vw:
            base3 = {k for k in self.D if vw['st']['part'].get(k) == 2} | ({vw['st']['unc']} if vw['st']['kind'] == 'cyc' else set())
            for a_, b_ in itertools.combinations(sorted(S3), 2):
                if (a_, b_) not in es and (b_, a_) not in es and not (a_ in base3 and b_ in base3): lits.append(self.E[a_, b_])
        if 'uncn' in v:                                    # sigma exchange: same |S3|, so sigma must not drop
            old_, new_ = self._oldnew(v); M = sorted(old_)
            expr = 0
            for m_ in M:
                rest = [x for x in M if x != m_]
                if new_[m_] is not None: expr = expr + self.dminus(vw, m_, new_[m_], rest)
                if old_[m_] is not None: expr = expr - self.dminus(vw, m_, old_[m_], rest)
            for a_, b_ in itertools.combinations(M, 2):
                cf = int(new_[a_] is not None and new_[a_] == new_[b_]) - int(old_[a_] is not None and old_[a_] == old_[b_])
                if cf: expr = expr + cf * self.E[a_, b_]
            assert self._s.Value(expr) == v['delta'], ('sigma expression disagrees with the witness count', self._s.Value(expr), v['delta'])
            tf = v.get('tie')
            if tf is None or tf[0] != 'col':               # a colouring needs no comparison of sigma
                lits.append(self.le(expr, -1 if tf is None else 0).Not())
            if tf is not None:
                if tf[0] == 'rec': lits += self.nogood_lits(tf[1], w, es)     # a violation found from the tie partition
                else: lits += self.tf_lits(vw, w, es, tf, old_, new_, v['uncn'] if v['with_y'] else unc)
        return lits
    def tf_lits(self, vw, w, es, tf, old_, new_, yp):
        """literals of the nogood for a Lemma 4 / Lemma 6(a) fact that fails for yp, the uncoloured vertex after the change old_ -> new_"""
        unc = vw['unc']; t = vw['t']
        def notin(n, i):
            if n in old_: return []
            l = self.inpart(vw, n, i)
            return [] if l is True else [l.Not()]
        def chk(x, i, val):
            e = self.dexp(vw, x, i, old_, new_)
            assert self._s.Value(e) == val, ('tie expression disagrees with the witness', x, i, self._s.Value(e), val)
            return e
        wp = lambda z: new_[z] if z in old_ else (None if z == unc else self.wpart(vw, w, z))
        adjw = lambda x: [z for z in self.V if z != x and w['used'][z] and ((x, z) in es or (z, x) in es)]
        cnt = lambda x, i: sum(1 for z in adjw(x) if wp(z) == i) + w['U'][x, i, t]
        if tf[0] == 'col':
            i = tf[1]; return [self.le(chk(yp, i, cnt(yp, i)), 2 if i < 2 else 1).Not()]
        if tf[0] == 'full':
            _, i, n = tf
            return [self.le(chk(yp, i, cnt(yp, i)), 3).Not(), self.E[yp, n].Not()] + notin(n, i) + [self.le(chk(n, i, cnt(n, i)), 2)]
        if tf[0] == 'adj':
            _, i, n1, n2 = tf
            return [self.le(chk(yp, i, cnt(yp, i)), 3).Not(), self.E[yp, n1].Not(), self.E[yp, n2].Not()] + notin(n1, i) + notin(n2, i) + [self.E[n1, n2]]
        if tf[0] == 'end':
            q = tf[1]
            return [self.le(chk(yp, 2, cnt(yp, 2)), 2).Not(), self.E[yp, q].Not(), self.le(chk(q, 2, cnt(q, 2)), 1)]
        if tf[0] == 'f6':
            _, x, p = tf; eo = chk(x, 1 - p, cnt(x, 1 - p)); ew = chk(x, p, cnt(x, p))
            return notin(x, p) + [self.ge(eo, 3), self.ge(eo - ew, 0)]
        if tf[0] == '6a':                                   # yp adjacent to x1, x2 of a K3 full component {x1, x2, x3} of part i, not to x3
            _, i, x1, x2, x3 = tf; X = (x1, x2, x3)
            lits = [self.E[yp, x1].Not(), self.E[yp, x2].Not(), self.E[yp, x3]] + [self.E[a_, b_].Not() for a_, b_ in itertools.combinations(X, 2)]
            for x in X: lits += notin(x, i) + [self.le(chk(x, i, cnt(x, i)), 2).Not()]
            return lits
        raise ValueError(tf)
    # ---- virtual moves: the uncoloured vertex has exactly 3 neighbours in a 3-part q, so it may move there (Lemma 4: they
    # are a K3 full component joined to it) and any of the three becomes the uncoloured vertex.  The move keeps |S3| and
    # sigma, so the new partition is again size-maximum and sigma-minimum and every fact holds in it.
    def vm_moves(self, vw, w, adj):
        t = vw['t']; unc = vw['unc']; ap = vw['ap'] if 'ap' in vw else vw['st'].get('apart'); out = []
        for q in (0, 1):
            if q == ap: continue                         # that is the active K4 itself: its other views are listed anyway
            nb = [z for z in adj[unc] if w['used'][z] and self.wpart(vw, w, z) == q]
            if len(nb) + w['U'][unc, q, t] != 3: continue
            out += [(q, vn) for vn in nb if vn < self.nd]
        return out
    def vm_view(self, vw, q, vn):
        part = dict(vw['part']); part[vw['unc']] = q; part.pop(vn, None)
        vw2 = dict(vw); vw2['part'] = part; vw2['unc'] = vn; vw2['ap'] = q
        vw2['sig'] = tuple(sorted((k, str(x)) for k, x in part.items())) + (vn,)
        return vw2
    def six_a(self, vw, w, adj, old_, new_, yp, i):
        """Lemma 6(a) for yp, uncoloured after the change, and the K3 full components of the 3-part i (not its active part)"""
        t = vw['t']; unc = vw['unc']; M = set(old_)
        def np_(z):
            if z in M: return new_[z]
            if z == unc: return None
            return self.wpart(vw, w, z)
        def dn(x): return sum(1 for z in adj[x] if w['used'][z] and np_(z) == i) + w['U'][x, i, t]
        nb = sorted(z for z in adj[yp] if w['used'][z] and z < self.nd and np_(z) == i)
        for x1, x2 in itertools.combinations(nb, 2):
            if x2 not in adj[x1] or dn(x1) != 2 or dn(x2) != 2: continue
            for x3 in sorted(adj[x1] & adj[x2]):
                if x3 < self.nd and x3 != yp and w['used'][x3] and np_(x3) == i and dn(x3) == 2 and x3 not in adj[yp]: return ('6a', i, x1, x2, x3)
        return None
    def vm_violations(self, vw, w, adj, kmax, limit, depth=0):
        out = []; u = vw['unc']
        for q, vn in self.vm_moves(vw, w, adj):
            old_ = {u: None, vn: q}; new_ = {u: q, vn: None}; base = dict(kind='vm', vw=vw, q=q, vn=vn)
            tf = self.tie_fact(vw, w, adj, dict(with_y=True, uncn=vn), old_, new_, 0)
            if not tf and 'v6a' not in OFF: tf = self.six_a(vw, w, adj, old_, new_, vn, 1 - q)
            if tf: out.append(dict(base, tf=tf))
            else:
                vw2 = self.vm_view(vw, q, vn)
                r2 = self.view_violations(vw2, w, adj, kmax, 1) or ([] if 'sig' in OFF else self.sigma_violations(vw2, w, adj, kmax, 1))
                if not r2 and depth + 1 < VMDEPTH: r2 = self.vm_violations(vw2, w, adj, kmax, 1, depth + 1)
                if r2: out.append(dict(base, rec=r2[0]))
            if len(out) >= limit: break
        return out
    def vm_lits(self, v, w, es):
        vw = v['vw']; u = vw['unc']; q = v['q']; vn = v['vn']
        key = ('vm3', vw['t'], vw.get('sig', ('base', u)), q)      # the moment belongs to the key (referee report 7, gap D)
        if key not in self._re: self._re[key] = self.eq(self.d(vw, u, q), 3)
        lits = [self._re[key].Not(), self.E[u, vn].Not()]; l = self.inpart(vw, vn, q)
        if l is not True: lits.append(l.Not())
        if 'tf' in v: return lits + self.tf_lits(vw, w, es, v['tf'], {u: None, vn: q}, {u: q, vn: None}, vn)
        r = v['rec']
        return lits + (self.vm_lits(r, w, es) if r.get('kind') == 'vm' else self.nogood_lits(r, w, es))
    @staticmethod
    def _oldnew(v):
        vw = v['vw']; unc = vw['unc']; old_ = {}; new_ = {}
        for i in v['IN']: old_[i] = vw['part'][i]; new_[i] = 2
        for o in v['OUT']: old_[o] = 2; new_[o] = None
        for o, P, _ in v['place']: new_[o] = P
        if v['with_y']: old_[unc] = None; new_[unc] = 2
        return old_, new_
    def tie_view(self, vw, v, old_, new_):
        """the partition after the exchange, as a view of the same moment"""
        part = dict(vw['part'])
        for m_, q in new_.items():
            if q is None: part.pop(m_, None)
            else: part[m_] = q
        yp = v['uncn'] if v['with_y'] else vw['unc']; vw2 = dict(vw); vw2['part'] = part; vw2['unc'] = yp
        vw2['sig'] = tuple(sorted((k, str(x)) for k, x in part.items())) + (yp,)
        return vw2
    def sigma_violations(self, vw, w, adj, kmax, limit, depth=0):
        """Exchanges that keep |S3| and every part admissible for certain, and lower sigma (edges inside parts).
        OUT: at most kmax named P3 vertices; IN: named 3-part vertices; with_y: the uncoloured vertex enters P3 and one
        vertex of OUT becomes uncoloured. Vertices leaving P3 are placed where they have at most 2 neighbours.
        Also (tie_fact): exchanges that keep sigma, after which Lemma 4 fails for the new uncoloured vertex."""
        nd = self.nd; t = vw['t']; unc = vw['unc']
        part = lambda k: self.wpart(vw, w, k)
        S3 = [k for k in self.D if vw['part'].get(k) == 2]
        UE = {k: self.ueff(vw, w, adj, k) for k in self.V}
        UE0 = UE; HID = [f for f in self.floats(vw) if w['used'][f] and w['F'][f, t] == 2] if 'hid' not in OFF else []
        def d3(o, P): return sum(1 for k in adj[o] if k != unc and part(k) == P) + w['U'][o, P, t]
        out = []
        for k in range(1, kmax + 1):
            for OUT in itertools.combinations(S3 + HID, k):
                base = set(S3) - set(OUT); oh = [f for f in OUT if f in HID]
                UE = {p: UE0[p] - sum(1 for f in oh if f in adj[p]) for p in self.V} if oh else UE0
                outside = [k_ for k_ in self.D if k_ != unc and vw['part'].get(k_) in (0, 1) and UE[k_] <= 1]
                for with_y in (True, False):
                    b0 = base | ({unc} if with_y else set())
                    if not xch.bipartite(b0, adj): continue
                    uy = UE[unc] if with_y else 0
                    if uy > 1: continue
                    need = k - (1 if with_y else 0)
                    cand = [p for p in outside if xch.bipartite(b0 | {p}, adj)]
                    for INo in itertools.combinations(cand, need):
                        if uy + sum(UE[p] for p in INo) > 1: continue
                        if not xch.bipartite(b0 | set(INo), adj): continue
                        for uncn in (list(OUT) if with_y else [None]):
                            placed = [o for o in OUT if o != uncn]; found = False
                            for order in itertools.permutations(placed):
                                for parts in itertools.product((0, 1), repeat=len(order)):
                                    ok = True; info = []
                                    for idx, (o, P) in enumerate(zip(order, parts)):
                                        sub = [i for i in INo if part(i) == P and i in adj[o]]
                                        add = [o2 for o2, P2 in zip(order[:idx], parts[:idx]) if P2 == P and o2 in adj[o]]
                                        if d3(o, P) - len(sub) + len(add) > 2: ok = False; break
                                        info.append((o, P, len(add)))
                                    if not ok: continue
                                    v = dict(vw=vw, OUT=list(OUT), with_y=with_y, IN=list(INo), place=info, uncn=uncn)
                                    old_, new_ = self._oldnew(v); M = set(old_); dl = 0
                                    for m_ in M:
                                        for x in adj[m_]:
                                            if x in M:
                                                if x < m_: continue
                                                ox, nx2 = old_[x], new_[x]
                                            else:
                                                if x == unc or not w['used'][x]: continue
                                                ox = nx2 = part(x)
                                            dl += int(new_[m_] is not None and new_[m_] == nx2) - int(old_[m_] is not None and old_[m_] == ox)
                                        if new_[m_] is not None: dl += w['U'][m_, new_[m_], t]
                                        if old_[m_] is not None: dl -= w['U'][m_, old_[m_], t]
                                    if dl < 0: v['delta'] = dl; out.append(v); found = True; break
                                    if 'tie' not in OFF:
                                        tv = self.tie_fact(vw, w, adj, v, old_, new_, dl)
                                        if not tv and dl == 0 and depth < TIEDEPTH and uy + sum(UE[p] for p in INo) == 0:
                                            vw2 = self.tie_view(vw, v, old_, new_)       # everything holds in the tie partition too
                                            r2 = self.view_violations(vw2, w, adj, kmax, 1) or self.sigma_violations(vw2, w, adj, kmax, 1, depth + 1)
                                            if r2: tv = ('rec', r2[0])
                                        if tv: v['delta'] = dl; v['tie'] = tv; out.append(v); found = True; break
                                if found: break
                            if len(out) >= limit: return out
        return out
    def tie_fact(self, vw, w, adj, v, old_, new_, dl):
        """The partition P' reached by an admissible exchange of equal size. If its uncoloured vertex y' can be coloured
        there, G is 8-colourable ('col', any dl). If dl = 0, P' is again size-maximum and sigma-minimum, so Lemma 4
        holds in it: with exactly 3 neighbours in a 3-part they form a K3 full component ('adj', 'full'); with exactly
        2 in P3 each of them has one P3-neighbour ('end'). Returns the first fact that fails in the witness."""
        t = vw['t']; unc = vw['unc']; M = set(old_); yp = v['uncn'] if v['with_y'] else unc
        def np_(z):
            if z in M: return new_[z]
            if z == unc: return None
            return self.wpart(vw, w, z)
        def dn(x, i): return sum(1 for z in adj[x] if w['used'][z] and np_(z) == i) + w['U'][x, i, t]
        for i in (0, 1):
            if dn(yp, i) <= 2: return ('col', i)
        if dn(yp, 2) <= 1: return ('col', 2)
        if dl != 0: return None
        for i in (0, 1):
            if dn(yp, i) != 3: continue
            nb = sorted(z for z in adj[yp] if w['used'][z] and np_(z) == i)
            for n in nb:
                if dn(n, i) >= 3: return ('full', i, n)
            for n1, n2 in itertools.combinations(nb, 2):
                if n2 not in adj[n1]: return ('adj', i, n1, n2)
        if dn(yp, 2) == 2:
            for q in sorted(adj[yp]):
                fixed3 = (q in M and new_[q] == 2) or (q not in M and q < self.nd and vw['part'].get(q) == 2)
                if fixed3 and dn(q, 2) >= 2: return ('end', q)
        if 'F6t' not in OFF:                              # F6 in the new partition: a 3-part vertex with at most 2 neighbours in the
            for x in self.D:                              # other 3-part has at least as many in its own (else moving it lowers sigma)
                if not w['used'][x] or x == yp: continue
                p = np_(x)
                if p in (0, 1) and dn(x, 1 - p) <= 2 and dn(x, 1 - p) < dn(x, p): return ('f6', x, p)
        return None
    def dexp(self, vw, x, i, old_, new_):
        """number of neighbours of x in part i after the exchange (solver expression)"""
        e = self.d(vw, x, i)
        for m_ in old_:
            if m_ == x: continue
            if old_[m_] == i: e = e - self.E[x, m_]
            if new_[m_] == i: e = e + self.E[x, m_]
        return e
    def le(self, e, k):
        b = self.m.NewBoolVar(''); self.m.Add(e <= k).OnlyEnforceIf(b); self.m.Add(e >= k + 1).OnlyEnforceIf(b.Not()); return b
    def run(self, kmax=2, rounds=300, tl=600, limit=120, out=None, quiet=False):
        twinall.load_cat(); nx_ = nc = nv = 0; t0 = time.time()
        if EAGERK6 and not getattr(self, '_k6', False):            # omega <= 5 for all 6-sets at once, instead of one cut per witness
            self._k6 = True
            for S in itertools.combinations(self.V, 6): self.m.AddBoolOr([self.E[i, k].Not() for i, k in itertools.combinations(S, 2)])
        for rnd in range(rounds):
            r, w = self.solve(tl)
            if not w:
                print('round', rnd, r, '| exchange nogoods', nx_, f'(virtual moves {nv})', '| catalogue nogoods', nc, f'| {time.time()-t0:.0f}s', flush=True); return r
            es = set(w['edges']); adj = {i: set() for i in self.V}
            for a, b in es: adj[a].add(b); adj[b].add(a)
            vio = []
            for st in self.states:
                if 'x' + st['name'] in OFF: continue
                for vw in self.views(st):
                    vio += self.view_violations(vw, w, adj, kmax, limit)
                    if 'sig' not in OFF: vio += self.sigma_violations(vw, w, adj, kmax, limit)
                    if VMDEPTH: vio += self.vm_violations(vw, w, adj, kmax, limit)
                    if len(vio) >= limit: break
                if len(vio) >= limit: break
            hb = []
            for st in self.states:                                       # the vertices hidden in P3 at one moment induce a bipartite graph
                Hd = [f for f in st['fl'] if w['used'][f] and w['F'][f, st['t']] == 2]
                cyc = odd_cycle(Hd, adj)
                if cyc: hb.append((st['t'], cyc))
            for t_, cyc in hb:
                self.m.AddBoolOr([self.FP[f, t_][2].Not() for f in cyc] + [self.E[a_, b_].Not() for a_, b_ in zip(cyc, cyc[1:] + cyc[:1])])
            if hb: nx_ += len(hb); continue
            G = nx.Graph(); G.add_nodes_from(i for i in self.V if w['used'][i]); G.add_edges_from(es)
            bad = [sorted(c)[:6] for c in nx.find_cliques(G) if len(c) >= 6] + ([] if 'cat' in OFF else twinall.cat.find_all(G, 6, 9, 60))
            if not quiet:
                f = vio[0] if vio else None
                print('round', rnd, 'SAT | used', sum(w['used']), '| exchanges', len(vio), '| reducible/K6', len(bad), f'| {time.time()-t0:.0f}s |',
                      ((self.states[f['vw']['t']]['name'], 'unc', self.nm(f['vw']['unc']), 'virtual move to', f['q'], 'out', self.nm(f['vn']), f.get('tf', 'rec')) if f.get('kind') == 'vm' else (self.states[f['vw']['t']]['name'], 'unc', self.nm(f['vw']['unc']), 'OUT', [self.nm(i) for i in f['OUT']], 'IN', [self.nm(i) for i in f['IN']], f['with_y'])) if f else '', flush=True)
            if not vio and not bad:
                if out: json.dump(dict(names=self.names, M=self.M, used=w['used'], B={str(k): v for k, v in w['B'].items()}, edges=w['edges'],
                                       U={f'{i},{p},{t}': v for (i, p, t), v in w['U'].items()}, F={f'{k},{t}': v for (k, t), v in w['F'].items()},
                                       states=[dict(name=s['name'], part={str(k): v for k, v in s['part'].items()}, unc=s['unc']) for s in self.states]), open(out, 'w'))
                print('CLEAN (consistent candidate)', f'{time.time()-t0:.0f}s', flush=True); return 'CLEAN'
            for v in vio:
                if v.get('kind') == 'vm': self.m.AddBoolOr(self.vm_lits(v, w, es)); nv += 1
                else: self.add_nogood(v, w, es)
                nx_ += 1
            for S in bad:
                self.m.AddBoolOr([self.E[i, k].Not() if (i, k) in es else self.E[i, k] for i, k in itertools.combinations(sorted(S), 2)]); nc += 1
        return 'ROUNDS'
    def nm(self, i): return self.names[i] if i < self.nd else f'f{i}'
