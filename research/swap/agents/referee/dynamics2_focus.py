#!/usr/bin/env python3
"""More walks on the chi = Delta blow-ups (the closest real analogues of the Delta = 9 setting) and C5[4,3,4,3,3]."""
import sys, collections, run, dynamics2
TOT = {'Pi': collections.Counter(), 'sigma': collections.Counter()}; allv = []
names = ['K9', 'C5[22221]', 'C5[22223]', 'C5[32323]', 'C5[K3]', 'C5[43433]']
for name, G, rs in run.NAMED:
    if name in names:
        for r in rs: dynamics2.do(name, G, r, int(sys.argv[1]), TOT, allv, True)
for tag in ('Pi', 'sigma'): print('TOTAL from %s-minimum starts: %s' % (tag, dict(sorted(TOT[tag].items()))))
print('violations:', len(allv))
for v in allv[:6]: print('  ', v)
