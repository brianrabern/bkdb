#!/usr/bin/env python3
"""Print the instances found by part2_r3.py in full (struct seed 1 only, where all four occur)."""
import collections, run, check, run2
from check import Inst, enum, bits, pc
for name, G, chi in run.gen_struct(1, 110):
    if not name.startswith('st1_104('): continue
    n = G.number_of_nodes(); edges = sorted(tuple(sorted(e)) for e in G.edges()); inf = check.info(n, edges)
    print(name, 'n', n, 'chi', inf['chi'], 'maxdeg', inf['maxdeg'], 'omega', max(len(c) for c in __import__('networkx').find_cliques(G)), 'edges', edges)
    for r in run.rvecs(chi - 1, 3):
        if 2 not in r or max(r) < 3: continue
        inst = Inst(n, edges, r, name); t = list(r).index(2); adj = inst.adj
        for v, sig, S in run2.enum2(inst, t)[2]:
            nbt = adj[v] & S[t]
            if pc(nbt) != 2: continue
            z1, z2 = bits(nbt)
            if adj[z1] >> z2 & 1: continue
            Z = inst.comp_of(z1, S[t])
            for b in range(len(r)):
                if b == t or r[b] < 3: continue
                for x in bits(S[b] & adj[v]):
                    own = adj[x] & S[b]
                    if adj[x] & S[t] != nbt or pc(own) != 2 or inst.comp_of(x, S[b]) != (own | 1 << x): continue
                    print('  r', r, 'y', v, 'parts', [sorted(bits(m)) for m in S], 'x', x, 'mates', sorted(bits(own)), 'z,z\'', (z1, z2), 'Z', sorted(bits(Z)),
                          'mates: nbrs on Z', {w: sorted(bits(adj[w] & Z)) for w in bits(own)}, 'adjacent to y', {w: bool(adj[w] >> v & 1) for w in bits(own)}, 'd_b(y)', pc(adj[v] & S[b]))
