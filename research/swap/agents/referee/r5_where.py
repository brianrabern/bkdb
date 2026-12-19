#!/usr/bin/env python3
"""Referee round 5: repeat `r5_dyn.py random 12 100000 13 200 520` and print the instances in which a long club was refilled."""
import sys, random, collections, time
import networkx as nx
from r5_core import Inst, static_tests, pc
from r5_dyn import simulate, crit_sub, rvecs3
rnd = random.Random(12); seen = set(); done = 0; t00 = time.time(); nmax = 13; tot = 0
while time.time() - t00 < 540 and tot < 4:
    n0 = rnd.randint(8, nmax + 2); p = rnd.choice([0.3, 0.4, 0.5, 0.6, 0.7, 0.8])
    G0 = nx.gnp_random_graph(n0, p, seed=rnd.randint(0, 10**9)); G, k = crit_sub(G0, rnd)
    if G is None or k < 4 or G.number_of_nodes() > nmax or G.number_of_nodes() < 7 or nx.density(G) == 1: continue
    key = nx.weisfeiler_lehman_graph_hash(G)
    if key in seen: continue
    seen.add(key); done += 1
    for r in rvecs3(k - 1) + [(k - 3, 2)]:
        inst = Inst(G, r, 'rnd12_%d' % done)
        if not inst.vertex_critical(): continue
        M, smin, PI = inst.enum(); PISET = set(PI); K = collections.Counter(); viol = []
        static_tests(inst, PI, K, viol, PISET)
        if len(r) == 3: simulate(inst, PI, PISET, 200, rnd, K, viol)
        q = K['refills, club with >=4 vertices']
        if q:
            tot += q; print(inst.name, 'n=%d' % inst.n, 'r=%s' % (r,), 'degrees', sorted(inst.deg), 'long refills', q, 'twin', K['  long refills twin'], 'edges', sorted(G.edges())); sys.stdout.flush()
print('graphs', done, 'long refills found', tot, '%.0fs' % (time.time() - t00))
