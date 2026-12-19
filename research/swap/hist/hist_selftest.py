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
            sg = sum(1 for a_ in range(3) for x in S[a_] for y in S[a_] if x < y and y in adj[x])
            parts.append((len(S[2]), v, asg, sg)); best = max(best, len(S[2]))
    full = any(xch.bipartite(set(u for u, a_ in enumerate(asg) if a_ == 2), adj) and col3([u for u, a_ in enumerate(asg) if a_ == 0], adj)
               and col3([u for u, a_ in enumerate(asg) if a_ == 1], adj) for asg in itertools.product((0, 1, 2), repeat=n))
    tot['colourable' if full else 'critical-like'][0] += 1
    H = object.__new__(hist.Hist); H.nd = n; H.D = range(n); H.V = range(n)
    w = dict(used=[True] * n, B={}, U=collections.defaultdict(int))
    if not parts: tot['critical-like'][1] += 1; return     # no admissible partition at all (chromatic number above 9)
    smin = min(sg for size, v, asg, sg in parts if size == best)
    rnd.shuffle(parts)
    for size, v, asg, sg in parts[:4000]:
        if size not in (best, best - 1): continue
        others = [u for u in range(n) if u != v]
        vw = dict(t=0, unc=v, part={u: a for u, a in zip(others, asg)}, st=dict(kind='K4'))
        hist.OFF.add('col'); vio = H.view_violations(vw, w, adj, 2, 1); hist.OFF.discard('col')
        if size == best:                                   # colouring exchanges: every report must be a proper colouring of G
            for c_ in [x for x in H.view_violations(vw, w, adj, 2, 50) if x['with_y'] and x['OUT'] and not x['IN']]:
                S = [[u for u, a_ in zip(others, asg) if a_ == q] for q in range(3)]
                S[2] = [u for u in S[2] if u not in c_['OUT']] + [v]
                for o, P, _ in c_['place']: S[P].append(o)
                ok = sorted(S[0] + S[1] + S[2]) == list(range(n)) and xch.bipartite(set(S[2]), adj) and col3(S[0], adj) and col3(S[1], adj)
                tot['col'][0] += 1; tot['col'][1] += 1 if ok else 0
                if not ok or not full: print('FALSE COLOURING', n, p, seed, v, asg, c_); sys.exit(1)
                break
        k = 'max' if size == best else 'sub'
        tot[k][0] += 1; tot[k][1] += 1 if vio else 0
        if k == 'max' and vio: print('FALSE VIOLATION', n, p, seed, v, asg, vio[0]); sys.exit(1)
        if size == best:                                   # sigma exchanges: nothing on sigma-minimum partitions
            hist.OFF.add('tie'); sv = H.sigma_violations(vw, w, adj, 2, 1); hist.OFF.discard('tie')   # tie facts need a graph that is not 8-colourable: tie_selftest.py
            k2 = 'sigmin' if sg == smin else 'sigsub'
            tot[k2][0] += 1; tot[k2][1] += 1 if sv else 0
            if k2 == 'sigmin' and sv: print('FALSE SIGMA VIOLATION', n, p, seed, v, asg, sg, smin, sv[0]); sys.exit(1)
if __name__ == '__main__':
    tot = {'max': [0, 0], 'sub': [0, 0], 'sigmin': [0, 0], 'sigsub': [0, 0], 'colourable': [0, 0], 'critical-like': [0, 0], 'col': [0, 0]}
    for seed in range(int(sys.argv[1]) if len(sys.argv) > 1 else 6):
        for n, p in ((8, 0.8), (9, 0.75), (9, 0.9), (10, 0.97)): run(n, p, seed, tot)
        print(seed, tot, flush=True)
