"""Floats against fixed parts: the one-moment exhausted-cycle scenario (EXH) with the parts of v1..v4 fixed, and the
same with v1..v4 floats forced to those parts, must give the same verdict; and floats left free must be satisfiable
exactly when some placement is. Also a check of the witness side: a CEGAR run with floats forced equals the fixed run."""
import sys, itertools
sys.path.insert(0, '.')
from scen import EXH
def build(parts, mode, M=13, o=(1, 2, 3, 4)):
    h, part = EXH(M, o, (1, 1, 1, 1), 4)
    for p, pp in zip(range(1, 5), parts): part[f'v{p}'] = pp if mode == 'fixed' else '?'
    cyc = ['e1'] + [f'r{p}' for p in range(1, 5)]
    st = h.state('F', part=part, unc='e1', active=cyc, kind='cyc', cyc=cyc)
    for p in range(1, 5):
        k = h.ix[f'v{p}']
        if mode == 'fixed': h.m.Add(h.CL[k, 0] == 1)
        else:
            h.m.AddBoolOr([h.FP[k, 0][2], h.CL[k, 0]])
            if mode == 'forced': h.m.Add(h.FP[k, 0][parts[p - 1]] == 1)
            else: h.m.Add(h.FP[k, 0][2] == 0)
    return h
bad = 0; anyfix = False
for parts in itertools.product((0, 1), repeat=4):
    a = build(parts, 'fixed').solve(60)[0]; b = build(parts, 'forced').solve(60)[0]
    anyfix |= a == 'SAT'; bad += a != b; print(parts, a, b, flush=True)
c = build((0, 0, 0, 0), 'free').solve(60)[0]; print('free', c); bad += (c == 'SAT') != anyfix
for parts in ((0, 0, 1, 0), (0, 1, 1, 1)):
    a = build(parts, 'fixed').run(rounds=40, tl=60, quiet=True); b = build(parts, 'forced').run(rounds=40, tl=60, quiet=True)
    print('cegar', parts, a, b, flush=True); bad += {a, b} == {'CLEAN', 'INFEASIBLE'}     # ROUNDS is no verdict
print('DISAGREEMENTS', bad)
