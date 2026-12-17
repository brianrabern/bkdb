#!/usr/bin/env python3
"""Round 3: light re-runs of research/swap/twinall/twinall.py (imported, not modified), 2 workers.
  A  OPTS=pure,named,no23  (M=40)                      reproduce: 'x2 !~ x3' is infeasible
  B  OPTS=pure,named + 'x2 and x3 in different 3-parts' closes the loophole of no23: the option encodes 'x2 not adjacent
     to x3', which is weaker than 'not club-mates' only if the two twins could sit in different parts
  C  OPTS=pure,named + 'x2 ~ x3'                        sanity: the model itself is satisfiable (round 0, no catalogue)"""
import sys, os, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', '..', 'twinall'))
import twinall
which = sys.argv[1:] or ['A', 'B', 'C']
for tag in which:
    t0 = time.time()
    if tag == 'A':
        m, Xv = twinall.build(L=5, M=40, opts=('pure', 'named', 'no23'))
    elif tag == 'B':
        m, Xv = twinall.build(L=5, M=40, opts=('pure', 'named')); m.Add(Xv['B'][Xv['X'][2]] != Xv['B'][Xv['X'][3]])
    else:
        m, Xv = twinall.build(L=5, M=40, opts=('pure', 'named')); m.Add(Xv['E'][Xv['X'][2], Xv['X'][3]] == 1)
    r, w = twinall.solve(m, Xv, tl=280, workers=2)
    print(tag, r, '%.0fs' % (time.time() - t0), flush=True)
