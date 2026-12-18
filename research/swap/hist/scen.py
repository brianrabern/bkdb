"""Scenarios for hist.py. Run: python3 scen.py NAME [M=18] [KMAX=2] [ROUNDS=400]

Common setting: D = c0 c1 c2 c3 c4 is an active 5-cycle (c0 its entrant), y = c2 leaves, Z = c3 c4 c0 c1 is the
leftover with ends z = c1, z' = c3. x is a twin of y in the K3 component X = {x, m, mp} of the 3-part 0, with one
further P3-neighbour u ("extra"). y has 4 neighbours in part 0, so it leaves to part 1.

H0  u lies in a K2 club {u, up}. Moments:
      A  D active, y uncoloured                       (K2 club not yet entered; w, its later entrant, in a 3-part)
      B  the triangle {w, u, up} active, u uncoloured
      K  the same partition seen from u's other home: K4 {u, x, m, mp} active in part 0;
         S3F fails there (every unmoved member has at least 4 neighbours in part 1), so x may enter Z
      C  x has entered Z: cycle x c3 c4 c0 c1 active, x uncoloured, u coloured in part 0
"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from hist import Hist

def H0(M, wpart=1, unmoved=('m', 'mp'), moments='ABKC', s3f=True, x2=None, bind=()):
    # x2 = 0/1: a second waiting twin of y, in that 3-part, whose extra is up (so both exits of the triangle release a twin)
    # bind: pairs (mate, 'Z' | 'K'): that unmoved mate is bound to the leftover Z, or to the K2 leftover {w, up}
    names = ['c0', 'c1', 'c2', 'c3', 'c4', 'x', 'm', 'mp', 'u', 'up', 'w'] + (['x2'] if x2 is not None else [])
    h = Hist(names, M); ix = h.ix; mdl = h.m
    h.clique(['x', 'm', 'mp'])
    for c, v in (('c1', 1), ('c2', 1), ('c3', 1), ('c0', 0), ('c4', 0)): h.edge('x', c, v)
    h.edge('x', 'u', 1); h.edge('x', 'up', 0)
    Z = ['c3', 'c4', 'c0', 'c1']
    ex = {'x2': x2} if x2 is not None else {}
    if x2 is not None:
        for c_, v in (('c1', 1), ('c2', 1), ('c3', 1), ('c0', 0), ('c4', 0), ('up', 1), ('u', 0)): h.edge('x2', c_, v)
    for mate, where in bind:
        for a_ in (('c1', 'c3') if where == 'Z' else ('w', 'up')): h.edge(mate, a_, 1)
    if 'A' in moments:
        A = h.state('A', part=dict(c0=2, c1=2, c3=2, c4=2, x=0, m=0, mp=0, u=2, up=2, w=wpart, **ex), unc='c2',
                    active=['c0', 'c1', 'c2', 'c3', 'c4'], kind='cyc', cyc=['c0', 'c1', 'c2', 'c3', 'c4'], comps=[['u', 'up']])
        vA = h.views(A)[0]; t = A['t']
        mdl.Add(h.U[ix['x'], 2, t] == 0)                   # P3-neighbours of x: c1, c3, u (and y = c2)
        mdl.Add(h.CL[ix['x'], t] == 1)                     # X is a K3 full component
        if x2 is not None: mdl.Add(h.U[ix['x2'], 2, t] == 0); mdl.Add(h.CL[ix['x2'], t] == 1)
        mdl.Add(h.d(vA, ix['c2'], 0) >= 4)                 # y leaves to part 1
    if 'B' in moments:
        B = h.state('B', part=dict(c0=2, c1=2, c3=2, c4=2, c2=1, x=0, m=0, mp=0, up=2, w=2, **ex), unc='u',
                    active=['w', 'u', 'up'], kind='cyc', cyc=['w', 'u', 'up'], comps=[Z])
        vBw = [v for v in h.views(B) if v['unc'] == ix['w']][0]
        if s3f: mdl.Add(h.d(vBw, ix['w'], wpart) == 3); mdl.Add(h.d(vBw, ix['w'], 1 - wpart) == 4)     # w entered under S3F
        mdl.Add(h.CL[ix['c2'], B['t']] == 1)               # y sits in a K3 component of part 1
        mdl.Add(h.CL[ix['x'], B['t']] == 1)
    if 'K' in moments:
        K = h.state('K', part=dict(c0=2, c1=2, c3=2, c4=2, c2=1, x=0, m=0, mp=0, up=2, w=2, **ex), unc='u',
                    active=['u', 'x', 'm', 'mp'], kind='K4', apart=0, comps=[Z, ['w', 'up']], same='B' if 'B' in moments else None)
        for vw in h.views(K):                              # S3F fails: no unmoved member has exactly 3 neighbours in part 1
            a = vw['unc']
            if a != ix['u'] and s3f and (a == ix['x'] or h.names[a] in unmoved): mdl.Add(h.d(vw, a, 1) >= 4)
        mdl.Add(h.CL[ix['c2'], K['t']] == 1)
    if 'C' in moments:
        C = h.state('C', part=dict(c0=2, c1=2, c3=2, c4=2, c2=1, m=0, mp=0, u=0, up=2, w=2, **ex), unc='x',
                    active=['x', 'c3', 'c4', 'c0', 'c1'], kind='cyc', cyc=['x', 'c3', 'c4', 'c0', 'c1'], comps=[['w', 'up']])
        mdl.Add(h.CL[ix['c2'], C['t']] == 1); mdl.Add(h.CL[ix['u'], C['t']] == 1)
    return h

def TW(M, slots, pure=True):
    """one moment: C5 active, a twin at each listed slot (sanity check against xch.py)"""
    names = ['c0', 'c1', 'c2', 'c3', 'c4'] + [f'x{i}' for i in slots]
    h = Hist(names, M); ix = h.ix
    for i in slots:
        for j in range(5): h.edge(f'x{i}', f'c{j}', 1 if j in ((i - 1) % 5, i, (i + 1) % 5) else 0)
    part = {f'c{j}': 2 for j in range(1, 5)}; part.update({f'x{i}': None for i in slots})
    return h, part

if __name__ == '__main__':
    a = dict(x.split('=') for x in sys.argv[2:]); name = sys.argv[1]; M = int(a.get('M', 18))
    if name == 'H0': h = H0(M, wpart=int(a.get('W', 1)), unmoved=tuple(x for x in a.get('UNMOVED', 'm,mp').split(',') if x), moments=a.get('MOM', 'ABKC'), s3f=a.get('S3F', '1') == '1',
                            x2=int(a['X2']) if 'X2' in a else None, bind=tuple(tuple(b.split(':')) for b in a['BIND'].split(',')) if a.get('BIND') else ())
    elif name == 'TW':
        slots = [int(x) for x in a.get('SLOTS', '1,2,3,4').split(',')]; res = {}
        import itertools
        for parts in itertools.product((0, 1), repeat=len(slots)):
            if parts[0] == 1: continue
            h, part = TW(M, slots)
            for i, p in zip(slots, parts): part[f'x{i}'] = p
            st = h.state('A', part=part, unc='c0', active=[f'c{j}' for j in range(5)], kind='cyc', cyc=[f'c{j}' for j in range(5)])
            for i in slots: h.m.Add(h.CL[h.ix[f'x{i}'], 0] == 1); h.m.Add(h.U[h.ix[f'x{i}'], 2, 0] == 0)
            print('parts', parts, flush=True); res[parts] = h.run(kmax=int(a.get('KMAX', 2)), rounds=int(a.get('ROUNDS', 400)), quiet=True)
        print(res); sys.exit()
    print(name, a, flush=True)
    h.run(kmax=int(a.get('KMAX', 2)), rounds=int(a.get('ROUNDS', 400)), tl=float(a.get('TL', 600)), out=a.get('OUT'))
