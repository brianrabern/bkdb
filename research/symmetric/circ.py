"""Symmetric counterexample hunt: circulant graphs C_n(S) of degree DEG that are not (DEG-1)-colourable.
BK at Delta=9 predicts that the only 9-regular hits contain K9; for DEG=8 the hunt looks for 8-regular graphs with
chi = 8 other than K9-free..., i.e. candidates for 8-mules / the balanced core (C5[K3] = C_15(1,4,5,6) must appear).
usage: python3 circ.py DEG NMIN NMAX   -> one line per n in circ_DEG.log; every non-colourable graph is listed with omega."""
import sys, itertools, math, time
import networkx as nx
from pysat.solvers import Cadical153

def colourable(n, S, k):
    nb = sorted(set(S) | {n - s for s in S})
    cl = [0] + [v for v in nb if all(((v - u) % n) in nb for u in [0])]      # greedy clique through 0 for symmetry breaking
    Q = [0]
    for v in nb:
        if all(((v - u) % n) in nb for u in Q): Q.append(v)
    var = lambda v, c: v * k + c + 1
    s = Cadical153()
    for v in range(n):
        s.add_clause([var(v, c) for c in range(k)])
        for d in nb:
            u = (v + d) % n
            if v < u:
                for c in range(k): s.add_clause([-var(v, c), -var(u, c)])
    if len(Q) > k: s.delete(); return False, len(Q)
    for i, v in enumerate(Q): s.add_clause([var(v, i)])
    r = s.solve(); s.delete(); return r, len(Q)

def omega(n, S):
    nb = sorted(set(S) | {n - s for s in S}); G = nx.Graph()
    G.add_nodes_from(nb); G.add_edges_from((a, b) for a in nb for b in nb if a < b and ((b - a) % n) in nb)
    return 1 + max((len(c) for c in nx.find_cliques(G)), default=0)

def classes(n, deg):
    half = [s for s in range(1, (n - 1) // 2 + 1)]; units = [u for u in range(1, n) if math.gcd(u, n) == 1]
    need = deg // 2; mid = [n // 2] if deg % 2 else []
    if deg % 2 and n % 2: return
    seen = set()
    for T in itertools.combinations(half, need):
        S = frozenset(T) | frozenset(mid)
        full = frozenset(S) | frozenset(n - s for s in S)
        if math.gcd(n, *S) != 1: continue                                     # connected only
        key = min(tuple(sorted({min((u * s) % n, n - (u * s) % n) for s in S})) for u in units)
        if key in seen: continue
        seen.add(key); yield sorted(S)

if __name__ == '__main__':
    deg, n0, n1 = map(int, sys.argv[1:4]); log = open(f'circ_{deg}.log', 'a')
    for n in range(n0, n1 + 1):
        t = time.time(); cnt = 0; hits = []
        for S in classes(n, deg):
            cnt += 1
            ok, q = colourable(n, S, deg - 1)
            if not ok: hits.append((S, omega(n, S)))
        line = f'n={n} graphs={cnt} not_{deg-1}_colourable={hits} {time.time()-t:.0f}s'
        print(line, flush=True); log.write(line + '\n'); log.flush()
