#!/usr/bin/env python3
"""Referee round 5: static tests (PIN, L5A, G, G4, D3; see r5_core.py) on named vertex-critical graphs.
python3 r5_static.py 332      only r = (3,3,2) instances (9-chromatic graphs)
python3 r5_static.py small    scaled-down instances: every r with a 2-part taken from run.NAMED, last part = designated 2-part
Graph list: run.NAMED (earlier referee rounds) plus a few extra joins."""
import sys, time, collections, itertools
import networkx as nx
sys.path.insert(0, __file__.rsplit('/', 1)[0])
import run
from r5_core import Inst, static_tests

EXTRA = [
 ('C7vK6', run.J(run.C(7), run.K(6)), [(3,3,2)]),
 ('C9vK6', run.J(run.C(9), run.K(6)), [(3,3,2)]),
 ('C5vMoservK2', run.J(run.C(5), run.moser, run.K(2)), [(3,3,2)]),
 ('MoservMoservK1', run.J(run.moser, run.moser, run.K(1)), [(3,3,2)]),
 ('C5[33332]vK2', run.J(run.blow([3,3,3,3,2]), run.K(2)), [(3,3,2)]),
 ('C7vC7vK3', run.J(run.C(7), run.C(7), run.K(3)), [(3,3,2)]),
 ('C5vC5vK1', run.J(run.C(5), run.C(5), run.K(1)), [(2,2,2)]),
 ('C7vC7vK1', run.J(run.C(7), run.C(7), run.K(1)), [(2,2,2)]),
 ('C9vC7vK1', run.J(run.C(9), run.C(7), run.K(1)), [(2,2,2)]),
 ('C7vK4', run.J(run.C(7), run.K(4)), [(2,2,2)]),
 ('C9vK4', run.J(run.C(9), run.K(4)), [(2,2,2)]),
 ('C7vC5vK2', run.J(run.C(7), run.C(5), run.K(2)), [(3,2,2)]),
 ('C7vK5', run.J(run.C(7), run.K(5)), [(3,2,2)]),
 ('C9vK5', run.J(run.C(9), run.K(5)), [(3,2,2)]),
 ('C7vMoser', run.J(run.C(7), run.moser), [(2,2,2), (3,2,1)]),
 ('C7vMoservK1', run.J(run.C(7), run.moser, run.K(1)), [(3,2,2)]),
]

def perms_last2(r):
    out = set()
    for p in itertools.permutations(r):
        if p[-1] == 2: out.add(tuple(sorted(p[:-1], reverse=True)) + (2,))
    return sorted(out)

if __name__ == '__main__':
    mode = sys.argv[1]; TOT = collections.Counter(); viol = []; rows = 0; t00 = time.time()
    for name, G, rs in run.NAMED + EXTRA:
        for r0 in rs:
            if 2 not in r0: continue
            for r in perms_last2(r0):
                if (mode == '332') != (r == (3, 3, 2)): continue
                if len(r) < 2: continue
                t0 = time.time(); inst = Inst(G, r, name)
                if inst.n > 17 or not inst.vertex_critical(): print('SKIP', name, r); continue
                M, smin, PI = inst.enum(); K = collections.Counter(); static_tests(inst, PI, K, viol)
                TOT.update(K); rows += 1
                print('%-16s n=%2d D=%2d r=%-5s |P3|max=%d sigma=%d maxsize=%d Pi-min=%d  %.0fs :: %s' % (name, inst.n, max(inst.deg), ''.join(map(str, r)), M, smin,
                      inst.n_maxsize, len(PI), time.time() - t0, ' '.join('%s=%d' % kv for kv in sorted(K.items()) if kv[0] != 'partitions' and not kv[0].startswith('D3 (') and not kv[0].startswith('D3 tie:'))))
                sys.stdout.flush()
    print('== TOTALS %s: %d (graph, r) instances, %.0fs ==' % (mode, rows, time.time() - t00))
    for k in sorted(TOT): print('  %-70s %d' % (k, TOT[k]))
    print('violations:', len(viol))
    for v in viol[:20]: print('  ', v)
