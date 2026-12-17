#!/usr/bin/env python3
"""Independent pure-Python brute force (networkx colouring by exhaustive search, no bitmask tables) to cross-check
./enum: number of admissible partitions, sigma_min and the exact set of sigma-minimum partitions."""
import itertools, sys, networkx as nx
import run, check
def colourable(G, S, k):
    S = list(S)
    def rec(i, col):
        if i == len(S): return True
        for c in range(k):
            if all(col.get(u) != c for u in G[S[i]]):
                col[S[i]] = c
                if rec(i + 1, col): return True
                del col[S[i]]
        return False
    return rec(0, {})
def brute(G, r):
    n = G.number_of_nodes(); s = len(r); adm = 0; best = None; mins = set(); cache = {}
    for v in range(n):
        rest = [u for u in range(n) if u != v]
        for assign in itertools.product(range(s), repeat=n - 1):
            parts = [frozenset(u for u, a in zip(rest, assign) if a == i) for i in range(s)]
            ok = True
            for i in range(s):
                key = (parts[i], r[i])
                if key not in cache: cache[key] = colourable(G, parts[i], r[i])
                if not cache[key]: ok = False; break
            if not ok: continue
            adm += 1; sig = sum(G.subgraph(p).number_of_edges() for p in parts)
            if best is None or sig < best: best, mins = sig, set()
            if sig == best: mins.add((v, tuple(sum(1 << u for u in p) for p in parts)))
    return adm, best, mins
for name, r in [('C5vK3', (3, 2)), ('C5vK3', (2, 2, 1)), ('C5vC5', (3, 2)), ('MoservK2', (3, 2)), ('Grotzsch', (2, 1)), ('C5vC5', (2, 2, 1))]:
    G = dict((a, b) for a, b, _ in run.NAMED)[name]
    n = G.number_of_nodes(); edges = sorted(tuple(sorted(e)) for e in G.edges())
    adm, best, mins = brute(G, r)
    head, P = check.enum(check.Inst(n, edges, r))
    same = mins == set((v, S) for v, _, S in P)
    print(name, r, 'brute: admissible', adm, 'sigma_min', best, '#MIN', len(mins), '| enum:', head['admissible'], head['sigma_min'], len(P), '| identical sets:', same)
