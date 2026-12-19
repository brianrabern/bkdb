#!/usr/bin/env python3
"""Referee round 5 control: the same static tests on size-maximum partitions that are NOT sigma-minimum.
The lemmas do not apply there; violations are expected and show that the tests can fail.  python3 r5_control.py SEED COUNT NMAX"""
import sys, random, collections, time
import networkx as nx
from r5_core import Inst, static_tests
from r5_dyn import crit_sub, rvecs3
seed, count, nmax = map(int, sys.argv[1:4]); rnd = random.Random(seed); seen = set(); done = 0; T = collections.Counter(); t0 = time.time()
while done < count and time.time() - t0 < 240:
    n0 = rnd.randint(8, nmax + 2); p = rnd.choice([0.3, 0.4, 0.5, 0.6, 0.7, 0.8])
    G, k = crit_sub(nx.gnp_random_graph(n0, p, seed=rnd.randint(0, 10**9)), rnd)
    if G is None or k < 4 or G.number_of_nodes() > nmax or G.number_of_nodes() < 7 or nx.density(G) == 1: continue
    key = nx.weisfeiler_lehman_graph_hash(G)
    if key in seen: continue
    seen.add(key); done += 1
    for r in rvecs3(k - 1) + [(k - 3, 2)]:
        inst = Inst(G, r)
        if not inst.vertex_critical(): continue
        M, smin, PI = inst.enum(); K = collections.Counter(); static_tests(inst, inst.nonmin[:20000], K, [], set(PI)); T.update(K); T['instances'] += 1
print('control on size-maximum, not sigma-minimum partitions: seed %d, %d graphs' % (seed, done))
for k in sorted(T):
    if not k.startswith('D3 ('): print('  %-70s %d' % (k, T[k]))
