import sys, itertools
sys.path.insert(0, '.')
from scen import EXH
o = tuple(int(c) for c in sys.argv[1]); parts = tuple(int(c) for c in sys.argv[2]); M = int(sys.argv[3]); tw = tuple(int(c) for c in sys.argv[4]) if len(sys.argv) > 4 else (1,1,1,1)
h, part = EXH(M, o, tw, 4)
for p, pp in zip(range(1, 5), parts): part[f'v{p}'] = pp
cyc = ['e1'] + [f'r{p}' for p in range(1, 5)]
st = h.state('F', part=part, unc='e1', active=cyc, kind='cyc', cyc=cyc)
for p in range(1, 5): h.m.Add(h.CL[h.ix[f'v{p}'], 0] == 1)
print(o, parts, tw, h.run(kmax=2, rounds=300, out=None), flush=True)
