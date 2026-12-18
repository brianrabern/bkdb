"""Self-test of Hist.view_violations (any uncoloured vertex, all of P3 named): on true size-maximum (3,3,2) partitions
of small random graphs it must report nothing; one size below the maximum it should usually report something."""
import sys, os, random, itertools, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import hist, xch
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
def run(n, p, seed, tot):
    rnd = random.Random(seed); adj = {i: set() for i in range(n)}
    for i in range(n):
        for j in range(i + 1, n):
            if rnd.random() < p: adj[i].add(j); adj[j].add(i)
    parts = []; best = -1
    for v in range(n):
        others = [u for u in range(n) if u != v]
        for asg in itertools.product((0, 1, 2), repeat=n - 1):
            S = [[], [], []]
            for u, a in zip(others, asg): S[a].append(u)
            if len(S[2]) < best - 1: continue
            if not xch.bipartite(set(S[2]), adj) or not col3(S[0], adj) or not col3(S[1], adj): continue
            parts.append((len(S[2]), v, asg)); best = max(best, len(S[2]))
    H = object.__new__(hist.Hist); H.nd = n; H.D = range(n); H.V = range(n)
    w = dict(used=[True] * n, B={}, U=collections.defaultdict(int))
    rnd.shuffle(parts)
    for size, v, asg in parts[:4000]:
        if size not in (best, best - 1): continue
        others = [u for u in range(n) if u != v]
        vw = dict(t=0, unc=v, part={u: a for u, a in zip(others, asg)}, st=dict(kind='K4'))
        vio = H.view_violations(vw, w, adj, 2, 1)
        k = 'max' if size == best else 'sub'
        tot[k][0] += 1; tot[k][1] += 1 if vio else 0
        if k == 'max' and vio: print('FALSE VIOLATION', n, p, seed, v, asg, vio[0]); sys.exit(1)
tot = {'max': [0, 0], 'sub': [0, 0]}
for seed in range(int(sys.argv[1]) if len(sys.argv) > 1 else 6):
    for n, p in ((8, 0.8), (9, 0.75), (9, 0.9)): run(n, p, seed, tot)
    print(seed, tot, flush=True)
