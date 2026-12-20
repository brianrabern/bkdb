"""Differential test of the nogood clauses of hist.py against true configurations.

A layout = one moment of a Hist model with variables only (no theory constraints): designated vertices (the
uncoloured one, fixed-part ones, floats, ghosts) and pool vertices.  A true configuration tau = a graph that is not
8-colourable with a size-maximum sigma-minimum partition, written as an assignment of the layout's variables
(unnamed vertices become counts U).  A witness w = tau after a few random mutations.  Every clause that
hist.py derives from w must be TRUE under tau and under every other true configuration of the same layout.
"""
import sys, os, random, itertools, collections, copy, pickle
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, '..'))
if os.environ.get('HISTFIX'): sys.path.insert(0, os.environ['HISTFIX'])
import hist, xch
print('hist module:', hist.__file__, file=sys.stderr)
from ortools.sat.python import cp_model
import truecfg as T

MUTW = [float(x) for x in os.environ.get('MUTW', '5,3,3,1.5,1,1,0.7,0,0,0,0,0').split(',')]
class H(hist.Hist):
    def __init__(self, nd, M, ghosts=()):
        self.m = m = cp_model.CpModel(); self.names = [f'n{i}' for i in range(nd)]; self.ix = {n: i for i, n in enumerate(self.names)}
        self.nd = nd; self.M = M; self.V = range(M); self.D = range(nd); self.E = {}
        for i in self.V:
            for k in self.V:
                if i < k: self.E[i, k] = self.E[k, i] = m.NewBoolVar(f'e{i}_{k}')
        self.free = list(range(nd, M)); self.B = {k: m.NewBoolVar(f'b{k}') for k in self.free}
        self.used = {k: m.NewBoolVar(f'used{k}') for k in self.free}
        for k in self.free:
            for i in self.V:
                if i != k: m.AddImplication(self.E[i, k], self.used[k])
        self.N = {}
        for i in self.V:
            for k in self.free:
                if i == k: continue
                for p in (0, 1):
                    n = m.NewBoolVar(''); l = self.B[k] if p else self.B[k].Not()
                    m.AddBoolAnd([self.E[i, k], l]).OnlyEnforceIf(n); m.AddBoolOr([self.E[i, k].Not(), l.Not(), n]); self.N[i, k, p] = n
        self.SP = {}; self.present = {g: m.NewBoolVar(f'present{g}') for g in ghosts}
        for g in self.present:
            for i in self.V:
                if i != g: m.AddImplication(self.E[i, g], self.present[g])
        self.states = []; self.U = {}; self.W = {}; self.CL = {}; self._re = {}; self.FP = {}; self._nf = {}; self._spf = {}
    def moment(self, part, unc, apart=None):
        m = self.m; t = 0
        for k in self.D:
            if part.get(k) == '?':
                self.FP[k, t] = [m.NewBoolVar(f'fp{k}_{p}') for p in range(3)]
                if k in self.present: m.Add(sum(self.FP[k, t]) == self.present[k])
                else: m.AddExactlyOne(self.FP[k, t])
        fl = [k for k in self.D if part.get(k) == '?']
        for f in fl:
            for i in self.V:
                if i != f:
                    for p in range(3): self.nf(i, f, p, t)
        for i in self.V:
            for p in range(3): self.U[i, p, t] = m.NewIntVar(0, 30, f'u{i}_{p}')
        return dict(t=t, unc=unc, part=dict(part), st=dict(kind='K4', apart=apart, name='X', t=0, fl=fl, part=dict(part), unc=unc))

def fixed_solver(h, A):
    """solver holding the values of all variables of h.m under the assignment A"""
    m = h.m.Clone(); es = set(A['edges'])
    for i in h.V:
        for k in h.V:
            if i < k: m.Add(h.E[i, k] == (1 if (i, k) in es else 0))
    for (k, t), fp in h.FP.items():
        for p in range(3): m.Add(fp[p] == (1 if A['F'][k, t] == p else 0))
    for g in h.present: m.Add(h.present[g] == (1 if A['used'][g] else 0))
    for k in h.free: m.Add(h.used[k] == (1 if A['used'][k] else 0)); m.Add(h.B[k] == A['B'][k])
    for key, u in h.U.items(): m.Add(u == A['U'][key])
    s = cp_model.CpSolver(); s.parameters.num_workers = 1; r = s.Solve(m)
    assert s.StatusName(r) in ('OPTIMAL', 'FEASIBLE'), ('assignment not representable', s.StatusName(r))
    return s

# ---- layouts and true configurations
def comps_of(S, adj):
    S = set(S); out = []; seen = set()
    for s in S:
        if s in seen: continue
        c = {s}; st = [s]
        while st:
            a = st.pop()
            for b in adj[a]:
                if b in S and b not in c: c.add(b); st.append(b)
        seen |= c; out.append(sorted(c))
    return out

def make_layout(adj, n, unc, part, rnd, nghost=2, npool=1, p_fix3=None):
    """choose roles; returns layout dict with the index map"""
    S2 = [v for v in part if part[v] == 2]; role = {unc: 'unc'}
    pf = rnd.choice((0.0, 0.3, 0.6, 1.0)) if p_fix3 is None else p_fix3
    for c in comps_of(S2, adj):
        if rnd.random() < pf:
            for v in c: role[v] = 'fix'
        else:
            pu = rnd.choice((0.0, 0.2, 0.5))
            for v in c: role[v] = 'unnamed' if rnd.random() < pu else ('ghost' if rnd.random() < 0.15 else 'float')
    w3 = rnd.choice(((5, 3, 1, 1, 1), (2, 5, 1, 1, 1), (2, 2, 2, 2, 2), (1, 1, 1, 1, 4), (3, 3, 0, 0, 2), (6, 1, 0, 0, 0), (1, 6, 1, 1, 0)))
    for v in part:
        if part[v] != 2: role[v] = rnd.choices(('fix', 'float', 'ghost', 'pool', 'unnamed'), weights=w3)[0]
    des = [unc] + [v for v in sorted(role) if role[v] == 'fix'] + [v for v in sorted(role) if role[v] == 'float'] + [v for v in sorted(role) if role[v] == 'ghost']
    ix = {v: i for i, v in enumerate(des)}; ng_real = sum(1 for v in role if role[v] == 'ghost')
    gslots = list(range(len(des), len(des) + nghost)); nd = len(des) + nghost
    pool = [v for v in sorted(role) if role[v] == 'pool']
    for j, v in enumerate(pool): ix[v] = nd + j
    M = nd + len(pool) + npool
    lpart = {}
    for v in des[1:]: lpart[ix[v]] = part[v] if role[v] == 'fix' else '?'
    for g in gslots: lpart[g] = '?'
    ghosts = [ix[v] for v in des if role[v] == 'ghost'] + gslots
    return dict(n=n, adj=adj, unc=unc, role=role, ix=ix, nd=nd, M=M, part=lpart, ghosts=ghosts, gslots=gslots, pslots=list(range(nd + len(pool), M)),
                fixed3=[ix[v] for v in des if role[v] == 'fix' and part[v] == 2])

def assignment(L, part):
    """the true configuration (graph of the layout, partition `part`) as an assignment; None if it does not fit the layout"""
    adj, role, ix, unc = L['adj'], L['role'], L['ix'], L['unc']
    if unc in part: return None
    for v, r in role.items():
        if r == 'fix' and L['part'][ix[v]] != part[v]: return None
        if r == 'pool' and part[v] == 2: return None
    f3 = {v for v, r in role.items() if r == 'fix' and part[v] == 2}
    for v in f3:
        if any(part.get(x) == 2 and x not in f3 for x in adj[v]): return None      # named components of P3 must be closed
    nd, M = L['nd'], L['M']; used = [False] * M; B = {k: 0 for k in range(nd, M)}; F = {}; U = collections.defaultdict(int)
    for v, i in ix.items():
        used[i] = True
        if i >= nd: B[i] = part[v]
        elif L['part'].get(i) == '?': F[i, 0] = part[v]
    for g in L['gslots']: F[g, 0] = None
    edges = sorted((min(ix[a], ix[b]), max(ix[a], ix[b])) for a in ix for b in adj[a] if b in ix and a < b)
    for v, i in ix.items():
        for x in adj[v]:
            if x not in ix: U[i, part[x], 0] += 1
    Ud = {(i, p, 0): U[i, p, 0] for i in range(M) for p in range(3)}
    return dict(used=used, B=B, edges=edges, U=Ud, F=F)

def mutate(L, A, rnd, nmut):
    """a witness: A after nmut random changes that keep the invariants the model enforces (fixed P3 edges, closure of the
    named components, absent vertices have nothing, hidden floats induce a bipartite graph)"""
    A = copy.deepcopy(A); nd, M = L['nd'], L['M']; f3 = set(L['fixed3']); es = set(A['edges']); log = []
    floats = [k for k in range(nd) if L['part'].get(k) == '?']
    def hidden(k): return k < nd and L['part'].get(k) == '?' and A['F'][k, 0] == 2
    def ok_edge(i, k):
        if i in f3 and k in f3: return False
        if (i in f3 and hidden(k)) or (k in f3 and hidden(i)): return False
        return A['used'][i] and A['used'][k]
    for _ in range(nmut):
        op = rnd.choices(('edge', 'float', 'U', 'gon', 'goff', 'pon', 'poff', 'edel3', 'eswapS', 'edelH', 'edelD', 'pflip'), weights=MUTW)[0]
        if op in ('edel3', 'eswapS', 'edelH', 'edelD'):
            fx3 = [k for k in range(1, nd) if L['part'].get(k) in (0, 1)]
            if op == 'edel3': cand = [(i, k) for (i, k) in es if i in fx3 and k in fx3 and L['part'][i] == L['part'][k]]
            elif op == 'edelH': cand = [(i, k) for (i, k) in es if hidden(i) and hidden(k)]
            elif op == 'edelD': cand = [(i, k) for (i, k) in es if k < nd and not (i in f3 and k in f3)]
            else: cand = [(i, k) for (i, k) in es if (i in fx3 and k in f3) or (k in fx3 and i in f3)]
            if not cand: continue
            i, k = rnd.choice(sorted(cand)); es.discard((i, k)); log.append((op, i, k))
            if op == 'eswapS' and rnd.random() < 0.7:
                a = i if i in fx3 else k; oth = [s for s in f3 if (min(a, s), max(a, s)) not in es and s not in (i, k)]
                if oth: s = rnd.choice(oth); es.add((min(a, s), max(a, s))); log.append(('eadd', a, s))
            continue
        if op == 'edge':
            i, k = sorted(rnd.sample(range(M), 2))
            if not ok_edge(i, k): continue
            es ^= {(i, k)}; log.append(('edge', i, k, (i, k) in es))
        elif op == 'float':
            cand = [k for k in floats if A['used'][k]]
            if not cand: continue
            k = rnd.choice(cand); p = rnd.choice([q for q in range(3) if q != A['F'][k, 0]])
            if p == 2 and any(((min(k, s), max(k, s)) in es) for s in f3): continue
            A['F'][k, 0] = p; log.append(('float', k, p))
        elif op == 'pflip':
            cand = [k for k in range(nd, M) if A['used'][k]]
            if not cand: continue
            k = rnd.choice(cand); A['B'][k] = 1 - A['B'][k]; log.append(('pflip', k))
        elif op == 'U':
            i = rnd.choice([i for i in range(M) if A['used'][i]]); p = rnd.randrange(3)
            if p == 2 and i in f3: continue
            dlt = rnd.choice((-1, 1, 1))
            if A['U'][i, p, 0] + dlt < 0: continue
            A['U'][i, p, 0] += dlt; log.append(('U', i, p, dlt))
        elif op in ('gon', 'pon'):
            cand = [g for g in (L['ghosts'] if op == 'gon' else range(nd, M)) if not A['used'][g]]
            if not cand: continue
            g = rnd.choice(cand); A['used'][g] = True; pr = rnd.choice((0.1, 0.3, 0.6))
            if op == 'gon': A['F'][g, 0] = rnd.choice((0, 1, 2))
            else: A['B'][g] = rnd.choice((0, 1))
            for i in range(M):
                if i != g and A['used'][i] and rnd.random() < pr and not (i in f3 and op == 'gon' and A['F'][g, 0] == 2): es.add((min(i, g), max(i, g)))
            log.append((op, g))
        else:
            cand = [g for g in (L['ghosts'] if op == 'goff' else range(nd, M)) if A['used'][g]]
            if not cand: continue
            g = rnd.choice(cand); A['used'][g] = False
            if op == 'goff': A['F'][g, 0] = None
            else: A['B'][g] = 0
            es = {e for e in es if g not in e}
            for p in range(3): A['U'][g, p, 0] = 0
            log.append((op, g))
    A['edges'] = sorted(es)
    adj = {i: set() for i in range(M)}
    for a, b in es: adj[a].add(b); adj[b].add(a)
    if hist.odd_cycle([f for f in floats if A['used'][f] and A['F'][f, 0] == 2], adj): return None, log
    return A, log

def classify(h, vw, v, w):
    """a label for the kind of clause, with the features that matter"""
    if v.get('kind') == 'vm':
        if 'tf' in v: return 'vm:' + v['tf'][0]
        return 'vm:rec>' + classify(h, None, v['rec'], w)
    vw = v['vw']; fl = set(h.floats(vw)); lab = []
    if 'uncn' in v:
        tf = v.get('tie'); lab.append('sig' if tf is None else 'tie:' + tf[0])
    else: lab.append('col' if (v['with_y'] and not v['IN']) else 'enl')
    if v['with_y']: lab.append('y')
    if any(i in fl and i in h.present for i in v['IN']): lab.append('INghost')
    elif any(i in fl for i in v['IN']): lab.append('INfloat')
    if any(i >= h.nd for i in v['IN']): lab.append('INpool')
    nh = sum(1 for o in v['OUT'] if o in fl)
    if nh: lab.append(f'OUThid{nh}')
    if 'sig' in vw: lab.append('derived')
    s = '+'.join(lab)
    if 'uncn' in v and v.get('tie') and v['tie'][0] == 'rec': s += '>' + classify(h, None, v['tie'][1], w)
    return s

def adj_of(A, M):
    adj = {i: set() for i in range(M)}
    for a, b in A['edges']: adj[a].add(b); adj[b].add(a)
    return adj

def clauses_from(L, w, lim=30, kmax=2, hv=None):
    """build a fresh model, derive every clause hist.py would add for the witness w.  Returns (h, vw, [(label, violation, lits)])"""
    if hv is None: h = H(L['nd'], L['M'], ghosts=L['ghosts']); vw = h.moment(L['part'], 0)
    else: h, vw = hv
    h._s = fixed_solver(h, w); es = set(w['edges']); adj = adj_of(w, L['M']); out = []
    vio = h.view_violations(vw, w, adj, kmax, lim)
    vio += h.sigma_violations(vw, w, adj, kmax, lim)
    if hist.VMDEPTH: vio += h.vm_violations(vw, w, adj, kmax, lim)
    for v in vio:
        lits = h.vm_lits(v, w, es) if v.get('kind') == 'vm' else h.nogood_lits(v, w, es)
        out.append((classify(h, vw, v, w), v, lits))
    return h, vw, out

def truth(h, A, cls):
    s = fixed_solver(h, A)
    return [any(s.BooleanValue(l) for l in lits) for _, _, lits in cls]
