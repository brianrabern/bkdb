"""True configurations: graphs that are not 8-colourable in the (3,3,2) sense with size-maximum, sigma-minimum partitions.
Independent of hist.py (CP-SAT colouring model + brute-force verification)."""
import itertools, random
from ortools.sat.python import cp_model

def bip(vs, adj):
    vs = set(vs); col = {}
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

def col3(vs, adj):
    vs = list(vs); col = {}
    def rec(i):
        if i == len(vs): return True
        v = vs[i]
        for c in range(3):
            if all(col.get(u) != c for u in adj[v]):
                col[v] = c
                if rec(i + 1): return True
                del col[v]
        return False
    return rec(0)

def sigma(parts, adj):
    return sum(1 for P in parts for x in P for y in P if x < y and y in adj[x])

def model(adj, n, allow_unc=True):
    m = cp_model.CpModel()
    b = {(v, c): m.NewBoolVar('') for v in range(n) for c in range(9)}
    for v in range(n): m.AddExactlyOne(b[v, c] for c in range(9))
    m.Add(sum(b[v, 8] for v in range(n)) == (1 if allow_unc else 0))
    for u in range(n):
        for v in adj[u]:
            if u < v:
                for c in range(8): m.AddBoolOr([b[u, c].Not(), b[v, c].Not()])
    p = {}
    for v in range(n):
        for j, cs in enumerate(((0, 1, 2), (3, 4, 5), (6, 7))):
            p[v, j] = m.NewBoolVar(''); m.Add(sum(b[v, c] for c in cs) == p[v, j])
    s3 = sum(p[v, 2] for v in range(n))
    ys = []
    for u in range(n):
        for v in adj[u]:
            if u < v:
                for j in range(3):
                    y = m.NewBoolVar(''); m.AddBoolOr([p[u, j].Not(), p[v, j].Not(), y]); ys.append(y)
    return m, b, p, s3, sum(ys)

def solve(m, seed=0, tl=30):
    s = cp_model.CpSolver(); s.parameters.num_workers = 1; s.parameters.random_seed = seed; s.parameters.max_time_in_seconds = tl
    r = s.Solve(m); return s.StatusName(r), s

def opt_partitions(adj, n, K=40, seed=0):
    """None if G is 8-colourable or has no partition; else (best, smin, list of (unc, part dict))"""
    m, b, p, s3, sg = model(adj, n, allow_unc=False)
    if solve(m)[0] != 'INFEASIBLE': return None
    m, b, p, s3, sg = model(adj, n); m.Maximize(s3); r, s = solve(m)
    if r != 'OPTIMAL': return None
    best = int(round(s.ObjectiveValue()))
    m, b, p, s3, sg = model(adj, n); m.Add(s3 == best); m.Minimize(sg); r, s = solve(m)
    assert r == 'OPTIMAL'; smin = int(round(s.ObjectiveValue()))
    m, b, p, s3, sg = model(adj, n); m.Add(s3 == best); m.Add(sg == smin); out = []
    rnd = random.Random(seed)
    for it in range(K):
        # random objective to spread the sample
        m.ClearObjective(); m.Maximize(sum(rnd.randint(0, 3) * p[v, j] for v in range(n) for j in range(3)) + sum(rnd.randint(0, 6) * b[v, 8] for v in range(n)))
        r, s = solve(m, seed=it)
        if r not in ('OPTIMAL', 'FEASIBLE'): break
        unc = [v for v in range(n) if s.Value(b[v, 8])][0]
        part = {v: [j for j in range(3) if s.Value(p[v, j])][0] for v in range(n) if v != unc}
        out.append((unc, part))
        m.AddBoolOr([b[unc, 8].Not()] + [p[v, part[v]].Not() for v in part])
    return best, smin, out

def verify(adj, n, best, smin, unc, part):
    S = [[v for v in part if part[v] == j] for j in range(3)]
    assert sorted(S[0] + S[1] + S[2] + [unc]) == list(range(n))
    assert bip(S[2], adj) and col3(S[0], adj) and col3(S[1], adj) and len(S[2]) == best and sigma(S, adj) == smin

# ---- graph families
def join(*gs):
    """join of graphs given as (n, edges)"""
    off = 0; E = []; blocks = []
    for n, es in gs:
        E += [(a + off, b + off) for a, b in es]; blocks.append(list(range(off, off + n))); off += n
    for B1, B2 in itertools.combinations(blocks, 2): E += [(a, b) for a in B1 for b in B2]
    return off, E
def K(n): return (n, list(itertools.combinations(range(n), 2)))
def C(n): return (n, [(i, (i + 1) % n) for i in range(n)])
def to_adj(n, E):
    adj = {i: set() for i in range(n)}
    for a, b in E:
        if a != b: adj[a].add(b); adj[b].add(a)
    return adj
def periphery(n, E, k, rnd, pmin=0.15, pmax=0.6):
    """add k vertices, each adjacent to a random subset of the earlier ones"""
    E = list(E)
    for j in range(k):
        pr = rnd.uniform(pmin, pmax)
        for i in range(n + j):
            if rnd.random() < pr: E.append((i, n + j))
    return n + k, E
def co_sparse(n, mm, rnd):
    prs = list(itertools.combinations(range(n), 2)); non = set(rnd.sample(prs, mm))
    return n, [e for e in prs if e not in non]
def del_edges(n, E, core_n, k, rnd):
    """delete up to k random edges not inside the first core_n vertices"""
    E = list(E); cand = [e for e in E if max(e) >= core_n]
    for e in rnd.sample(cand, min(k, len(cand))): E.remove(e)
    return n, E

CORES = [lambda: join(K(3), C(5), C(5)), lambda: join(K(6), C(5)), lambda: join(K(4), C(5), K(2)), lambda: join(K(1), C(5), C(5), K(2)),
         lambda: join(K(9)), lambda: join(K(4), C(7), K(2)), lambda: join(K(3), C(5), C(7))]
def gen_graph(rnd):
    """a random graph that is probably not 8-colourable: a critical core plus a random periphery, or a co-sparse graph"""
    if rnd.random() < 0.25:
        n = rnd.choice((10, 11, 12)); return co_sparse(n, rnd.randint(2, n - 6), rnd)
    n, E = rnd.choice(CORES)(); k = rnd.randint(0, max(0, 16 - n))
    return periphery(n, E, k, rnd)
