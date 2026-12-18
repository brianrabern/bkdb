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

def W(M, mb='P4', mpb='P4', same=False, moments='BKC', wpart=1, unmoved=('m', 'mp'), tw=False):
    """Forced refill seen at the K4: u (out of the triangle w u up) has arrived at X = {x, m, mp}; x is bound to the
    leftover Z = c3 c4 c0 c1 of y = c2 and is adjacent to y; each unmoved mate is bound to another closed component of
    P3 (mb, mpb: 'P4' = a long leftover, 'K2' = an edge; same=True: both to the same one). S3F fails at the K4."""
    def comp(kind, tag): return [f'{tag}{i}' for i in range(4 if kind == 'P4' else 2)]
    cm = comp(mb, 'q') if 'm' in unmoved else []
    cmp_ = cm if same else (comp(mpb, 'r') if 'mp' in unmoved else [])
    # tw: a mate bound to a long leftover would be its first refill, hence (C4) adjacent to the vertex that left it:
    # ym (ymp) sits in part 1 in a K3 component, adjacent to the two ends of that leftover and to the mate
    tws = []
    if tw and cm and mb == 'P4': tws.append(('ym', cm, ['m'] + (['mp'] if same and 'mp' in unmoved else [])))
    if tw and cmp_ and not same and mpb == 'P4': tws.append(('ymp', cmp_, ['mp']))
    names = ['c0', 'c1', 'c2', 'c3', 'c4', 'x', 'm', 'mp', 'u', 'up', 'w'] + cm + ([] if same else cmp_) + [t_[0] for t_ in tws]
    h = Hist(names, M); ix = h.ix; mdl = h.m
    for yn, cc, mates in tws:
        h.edge(yn, cc[0]); h.edge(yn, cc[-1]); h.edge(yn, cc[1], 0); h.edge(yn, cc[2], 0)
        for mt in mates: h.edge(yn, mt)
    for c_, v in (('c1', 1), ('c2', 1), ('c3', 1), ('c0', 0), ('c4', 0)): h.edge('x', c_, v)
    h.edge('c2', 'c1'); h.edge('c2', 'c3'); h.edge('c2', 'c0', 0); h.edge('c2', 'c4', 0)
    h.edge('x', 'u', 1)
    Z = ['c3', 'c4', 'c0', 'c1']; other = ([cm] if cm else []) + ([cmp_] if cmp_ and not same else [])
    if cm: h.edge('m', cm[0]); h.edge('m', cm[-1])
    if cmp_: h.edge('mp', cmp_[0]); h.edge('mp', cmp_[-1])
    s3 = {k: 2 for k in Z + [y_ for o in other for y_ in o]}
    yp = {t_[0]: 1 for t_ in tws}
    if 'B' in moments:
        B = h.state('B', part=dict(c2=1, x=0, m=0, mp=0, up=2, w=2, **s3, **yp), unc='u', active=['w', 'u', 'up'], kind='cyc',
                    cyc=['w', 'u', 'up'], comps=[Z] + other)
        vBw = [v for v in h.views(B) if v['unc'] == ix['w']][0]
        mdl.Add(h.d(vBw, ix['w'], wpart) == 3); mdl.Add(h.d(vBw, ix['w'], 1 - wpart) == 4)
        mdl.Add(h.CL[ix['c2'], B['t']] == 1); mdl.Add(h.CL[ix['x'], B['t']] == 1)
        for yn in yp: mdl.Add(h.CL[ix[yn], B['t']] == 1)
    if 'K' in moments:
        K = h.state('K', part=dict(c2=1, x=0, m=0, mp=0, up=2, w=2, **s3, **yp), unc='u', active=['u', 'x', 'm', 'mp'], kind='K4', apart=0,
                    comps=[Z, ['w', 'up']] + other, same='B' if 'B' in moments else None)
        for vw in h.views(K):
            a_ = vw['unc']
            if a_ != ix['u'] and (a_ == ix['x'] or h.names[a_] in unmoved): mdl.Add(h.d(vw, a_, 1) >= 4)
        mdl.Add(h.CL[ix['c2'], K['t']] == 1)
        for yn in yp: mdl.Add(h.CL[ix[yn], K['t']] == 1)
        h.edge('u', 'w'); h.edge('u', 'up')
    if 'C' in moments:
        C = h.state('C', part=dict(c2=1, m=0, mp=0, u=0, up=2, w=2, **s3, **yp), unc='x', active=['x', 'c3', 'c4', 'c0', 'c1'], kind='cyc',
                    cyc=['x', 'c3', 'c4', 'c0', 'c1'], comps=[['w', 'up']] + other)
        mdl.Add(h.CL[ix['c2'], C['t']] == 1); mdl.Add(h.CL[ix['u'], C['t']] == 1)
        for yn in yp: mdl.Add(h.CL[ix[yn], C['t']] == 1)
    return h

def CAN(M, ux='c1', moments='ABKC', unmoved=('n', 'np'), xun=('m', 'mp'), c1part=1, wpart=0, ncl=False):
    """Canonical exit (the vertex next to the entrant leaves). Fresh path club c1 c2 c3 c4; e enters from the K4
    E = {u, e, n, np} of part 0 (S3F fails there), c1 leaves, and the first refill is by x, which then is adjacent to
    e, c2 and (C4) c1, and lies in a K3 club X = {x, m, mp} of part 1.
    ux = 'c1': c1 itself arrives at X and x enters at once (x is a pure twin).
    ux = 'tri': c1 goes to part c1part; later ux, out of a triangle w ux up of P3 (w from part wpart), arrives at X.
    Moments: A (E active), B (cycle active, c1 leaving), K (K4 at X, S3F fails), C (x has entered)."""
    tri = ux == 'tri'
    names = ['c1', 'c2', 'c3', 'c4', 'e', 'u', 'n', 'np', 'x', 'm', 'mp'] + (['ux', 'up', 'w'] if tri else [])
    h = Hist(names, M); ix = h.ix; mdl = h.m
    h.clique(['x', 'm', 'mp'])
    for c_, v in (('e', 1), ('c1', 1), ('c2', 1), ('c3', 0), ('c4', 0)): h.edge('x', c_, v)
    for c_, v in (('c1', 1), ('c4', 1), ('c2', 0), ('c3', 0)): h.edge('e', c_, v)
    P = ['c1', 'c2', 'c3', 'c4']; Z = ['c2', 'c3', 'c4', 'e']
    t3 = dict(ux=2, up=2, w=wpart) if tri else {}
    if ncl:                                                # Lemma H: the mate n is adjacent to c1 and not to x1
        h.edge('n', 'c1'); h.edge('n', 'x', 0)
    if ux == 'E':                                          # Lemma H (i): c1 arrives at {u, n, np}
        A = h.state('A', part=dict(c1=2, c2=2, c3=2, c4=2, e=0, n=0, np=0, x=1, m=1, mp=1), unc='u', active=['u', 'e', 'n', 'np'],
                    kind='K4', apart=0, comps=[P])
        for vw in h.views(A):
            if h.names[vw['unc']] in ('e', 'n', 'np'): mdl.Add(h.d(vw, vw['unc'], 1) >= 4)
        B = h.state('B', part=dict(e=2, c2=2, c3=2, c4=2, u=0, n=0, np=0, x=1, m=1, mp=1), unc='c1', active=['e', 'c1', 'c2', 'c3', 'c4'],
                    kind='cyc', cyc=['e', 'c1', 'c2', 'c3', 'c4'])
        K = h.state('K', part=dict(e=2, c2=2, c3=2, c4=2, u=0, n=0, np=0, x=1, m=1, mp=1), unc='c1', active=['c1', 'u', 'n', 'np'],
                    kind='K4', apart=0, comps=[Z], same='B')
        return h
    if 'A' in moments:
        A = h.state('A', part=dict(c1=2, c2=2, c3=2, c4=2, e=0, n=0, np=0, x=1, m=1, mp=1, **t3), unc='u', active=['u', 'e', 'n', 'np'],
                    kind='K4', apart=0, comps=[P] + ([['ux', 'up']] if tri else []))
        for vw in h.views(A):
            a_ = vw['unc']
            if a_ == ix['e'] or h.names[a_] in unmoved: mdl.Add(h.d(vw, a_, 1) >= 4)
        mdl.Add(h.CL[ix['x'], A['t']] == 1)
    if 'B' in moments:
        B = h.state('B', part=dict(e=2, c2=2, c3=2, c4=2, u=0, n=0, np=0, x=1, m=1, mp=1, **t3), unc='c1', active=['e', 'c1', 'c2', 'c3', 'c4'],
                    kind='cyc', cyc=['e', 'c1', 'c2', 'c3', 'c4'], comps=[['ux', 'up']] if tri else [])
        vB = [v for v in h.views(B) if v['unc'] == ix['c1']][0]
        mdl.Add(h.d(vB, ix['c1'], c1part) == 3)
        mdl.Add(h.CL[ix['x'], B['t']] == 1)
    if not tri:
        if 'K' in moments:
            K = h.state('K', part=dict(e=2, c2=2, c3=2, c4=2, u=0, n=0, np=0, x=1, m=1, mp=1), unc='c1', active=['c1', 'x', 'm', 'mp'],
                        kind='K4', apart=1, comps=[Z], same='B' if 'B' in moments else None)
            for vw in h.views(K):
                a_ = vw['unc']
                if a_ == ix['x'] or h.names[a_] in xun: mdl.Add(h.d(vw, a_, 0) >= 4)
        if 'C' in moments:
            C = h.state('C', part=dict(e=2, c2=2, c3=2, c4=2, u=0, n=0, np=0, c1=1, m=1, mp=1), unc='x', active=['x', 'c2', 'c3', 'c4', 'e'],
                        kind='cyc', cyc=['x', 'c2', 'c3', 'c4', 'e'])
            mdl.Add(h.CL[ix['c1'], C['t']] == 1)
            if ncl: mdl.Add(h.U[ix['n'], 2, C['t']] == 0); mdl.Add(h.CL[ix['n'], C['t']] == 1)
    else:
        h.edge('x', 'ux', 1); h.edge('x', 'up', 0)
        if 'T' in moments:
            T = h.state('T', part=dict(e=2, c2=2, c3=2, c4=2, u=0, n=0, np=0, x=1, m=1, mp=1, c1=c1part, up=2, w=2), unc='ux',
                        active=['w', 'ux', 'up'], kind='cyc', cyc=['w', 'ux', 'up'], comps=[Z])
            mdl.Add(h.CL[ix['c1'], T['t']] == 1); mdl.Add(h.CL[ix['x'], T['t']] == 1)
        if 'K' in moments:
            K = h.state('K', part=dict(e=2, c2=2, c3=2, c4=2, u=0, n=0, np=0, x=1, m=1, mp=1, c1=c1part, up=2, w=2), unc='ux',
                        active=['ux', 'x', 'm', 'mp'], kind='K4', apart=1, comps=[Z, ['w', 'up']], same='T' if 'T' in moments else None)
            for vw in h.views(K):
                a_ = vw['unc']
                if a_ == ix['x'] or h.names[a_] in xun: mdl.Add(h.d(vw, a_, 0) >= 4)
            mdl.Add(h.CL[ix['c1'], K['t']] == 1)
        if 'C' in moments:
            C = h.state('C', part=dict(e=2, c2=2, c3=2, c4=2, u=0, n=0, np=0, ux=1, m=1, mp=1, c1=c1part, up=2, w=2), unc='x',
                        active=['x', 'c2', 'c3', 'c4', 'e'], kind='cyc', cyc=['x', 'c2', 'c3', 'c4', 'e'], comps=[['w', 'up']])
            mdl.Add(h.CL[ix['c1'], C['t']] == 1); mdl.Add(h.CL[ix['ux'], C['t']] == 1)
    return h

def PURE4(M, last=10, s3f='all', only=None):
    """Canonical exit, every refill an immediate swap: e enters the fresh path club c1 c2 c3 c4 from E = {u, e, n, np}
    (part 0); c_j leaves and arrives at the club X_j = {x_j, a_j, b_j} (parts 1, 0, 1), x_j enters at once; finally c4
    arrives at {u, n, np} and n enters: the cycle n e x1 x2 x3 has no unmoved vertex. Ten consecutive moments.
    last: number of moments to model. s3f: 'all' = S3F fails for every unmoved member of every K4, 'x' = only for the
    member that enters P3."""
    names = ['c1', 'c2', 'c3', 'c4', 'e', 'u', 'n', 'np', 'x1', 'a1', 'b1', 'x2', 'a2', 'b2', 'x3', 'a3', 'b3']
    h = Hist(names, M); ix = h.ix; mdl = h.m
    base = dict(c1=2, c2=2, c3=2, c4=2, e=0, u=0, n=0, np=0, x1=1, a1=1, b1=1, x2=0, a2=0, b2=0, x3=1, a3=1, b3=1)
    def st(name, upd, unc, active, kind, comps=(), same=None, apart=None):
        base.update(upd); part = {k: v for k, v in base.items() if k != unc}
        return h.state(name, part=part, unc=unc, active=active, kind=kind, cyc=active if kind == 'cyc' else None, comps=comps, same=same, apart=apart)
    def fail(S, who, q):
        for vw in h.views(S):
            if h.names[vw['unc']] in who: mdl.Add(h.d(vw, vw['unc'], q) >= 4)
    seq = [
        ('S0', {}, 'u', ['u', 'e', 'n', 'np'], 'K4', [['c1', 'c2', 'c3', 'c4']], None, 0, ('e', 'n', 'np'), 1),
        ('S1', dict(e=2), 'c1', ['e', 'c1', 'c2', 'c3', 'c4'], 'cyc', [], None, None, (), None),
        ('S2', {}, 'c1', ['c1', 'x1', 'a1', 'b1'], 'K4', [['c2', 'c3', 'c4', 'e']], 'S1', 1, ('x1', 'a1', 'b1'), 0),
        ('S3', dict(c1=1, x1=2), 'c2', ['x1', 'c2', 'c3', 'c4', 'e'], 'cyc', [], None, None, (), None),
        ('S4', {}, 'c2', ['c2', 'x2', 'a2', 'b2'], 'K4', [['c3', 'c4', 'e', 'x1']], 'S3', 0, ('x2', 'a2', 'b2'), 1),
        ('S5', dict(c2=0, x2=2), 'c3', ['x2', 'c3', 'c4', 'e', 'x1'], 'cyc', [], None, None, (), None),
        ('S6', {}, 'c3', ['c3', 'x3', 'a3', 'b3'], 'K4', [['c4', 'e', 'x1', 'x2']], 'S5', 1, ('x3', 'a3', 'b3'), 0),
        ('S7', dict(c3=1, x3=2), 'c4', ['x3', 'c4', 'e', 'x1', 'x2'], 'cyc', [], None, None, (), None),
        ('S8', {}, 'c4', ['c4', 'n', 'u', 'np'], 'K4', [['e', 'x1', 'x2', 'x3']], 'S7', 0, ('n', 'np'), 1),
        ('S9', dict(c4=0, n=2), 'e', ['n', 'e', 'x1', 'x2', 'x3'], 'cyc', [], None, None, (), None)]
    done = set()
    for name, upd, unc, active, kind, comps, same, apart, who, q in seq[:last]:
        if only and name not in only: base.update(upd); continue
        S = st(name, upd, unc, active, kind, comps, same if same in done else None, apart); done.add(name)
        if who: fail(S, [w_ for w_ in who if s3f == 'all' or w_ in s3f.split('+')], q)
    return h

def CLO(M, cp=(1, 0, 1, 0), mode='II', bmode='B', pb=(1, 1), moments='ALTF', qp=None, full=None):
    """Closure of a canonically consumed path club c1..c4 (CANONICAL.md, sections 8-9). The exhausting entrant n is an
    unmoved mate of the first entrant e, bound at the start to another club B = {b1, b2} (a K2 club here).
    Moments: A (E = {u, e, n, np} active, e about to enter), L (last cycle x3 c4 e x1 x2 active, c4 about to leave),
    T (the K4 {w, n, u, np} active: mode II, np unmoved; w arrives from part 1), F (n has entered: all five moved).
    cp: parts of c1..c4 after they left. bmode 'B': b1, b2 both still in P3 at L. pb: parts of b1, b2 at T.
    Nothing between the moments is modelled (unnamed neighbours may move)."""
    names = ['c1', 'c2', 'c3', 'c4', 'e', 'u', 'n', 'np', 'x1', 'x2', 'x3', 'b1', 'b2', 'w'] + (['a1'] if mode == 'Ib' else []) + (['q1', 'q2'] if qp else []) + ({'m': ['wv'], 'd0': ['wp', 'vp'], 'd1': ['wp', 'vp']}[full] if full else [])
    h = Hist(names, M); ix = h.ix; mdl = h.m
    for b_ in ('b1', 'b2'): h.edge('n', b_)
    for c_ in ('c1', 'c2', 'c3', 'c4'): h.edge('n', c_, 0)
    for a_, b_, v in (('x1', 'c1', 1), ('x1', 'c2', 1), ('x2', 'c3', 1), ('x3', 'c4', 1), ('x1', 'c3', 0), ('x1', 'c4', 0), ('x2', 'c4', 0)):
        h.edge(a_, b_, v)
    def cl(S, who):
        for k in who: mdl.Add(h.CL[ix[k], S['t']] == 1)
    def fail(S, who, q):
        for vw in h.views(S):
            if h.names[vw['unc']] in who: mdl.Add(h.d(vw, vw['unc'], q) >= 4)
    if mode == 'Ib':                                        # np left for part 1 before e entered; a1 took its place
        return CLO_Ib(h, cp, bmode, pb, moments, cl, fail, qp, full)
    if 'A' in moments:
        A = h.state('A', part=dict(c1=2, c2=2, c3=2, c4=2, b1=2, b2=2, e=0, n=0, np=0, x1=1, x2=0, x3=1, w=1), unc='u',
                    active=['u', 'e', 'n', 'np'], kind='K4', apart=0, comps=[['c1', 'c2', 'c3', 'c4'], ['b1', 'b2']])
        fail(A, ('e', 'n', 'np'), 1); cl(A, ('x1', 'x2', 'x3', 'w'))
    if 'L' in moments:
        bp = dict(b1=2, b2=2) if bmode == 'B' else dict(b1=pb[0], b2=2)
        L = h.state('L', part=dict(c1=cp[0], c2=cp[1], c3=cp[2], e=2, x1=2, x2=2, x3=2, u=0, n=0, np=0, w=1, **bp), unc='c4',
                    active=['x3', 'c4', 'e', 'x1', 'x2'], kind='cyc', cyc=['x3', 'c4', 'e', 'x1', 'x2'],
                    comps=[['b1', 'b2']] if bmode == 'B' else [['b2']])
        cl(L, ('c1', 'c2', 'c3', 'n', 'w'))
    if 'T' in moments:
        T = h.state('T', part=dict(c1=cp[0], c2=cp[1], c3=cp[2], c4=cp[3], e=2, x1=2, x2=2, x3=2, u=0, n=0, np=0, b1=pb[0], b2=pb[1]), unc='w',
                    active=['w', 'n', 'u', 'np'], kind='K4', apart=0, comps=[['e', 'x1', 'x2', 'x3']])
        fail(T, ('n', 'np'), 1); cl(T, ('c1', 'c2', 'c3', 'c4', 'b1', 'b2'))
    if 'F' in moments:
        F = h.state('F', part=dict(c1=cp[0], c2=cp[1], c3=cp[2], c4=cp[3], x1=2, x2=2, x3=2, n=2, u=0, w=0, np=0, b1=pb[0], b2=pb[1]), unc='e',
                    active=['n', 'e', 'x1', 'x2', 'x3'], kind='cyc', cyc=['n', 'e', 'x1', 'x2', 'x3'])
        cl(F, ('c1', 'c2', 'c3', 'c4', 'b1', 'b2'))
    return h

def CLO_Ib(h, cp, bmode, pb, moments, cl, fail, qp=None, full=None):
    """Mode I, order np, e, n: the club {e, n, np} lost np to part 1 (arrival a1) before e entered; E = {u, a1, e, n};
    the last K4 is {w, n, u, a1} and n is its only unmoved vertex."""
    ix = h.ix; mdl = h.m
    for a_ in ('a1', 'e', 'n'): h.edge('np', a_)             # the K4 {a1, e, n, np} of the first activation
    # full: every neighbour of e and of n is named (Proposition E). e: a1 u n | c1 c4 | x1 np w w'; n: a1 u e | b1 b2 | np x3 w v'
    fx = {}; fT = {}
    if full:
        h.edge('e', 'w'); h.edge('n', 'w')
        if full == 'm': h.edge('e', 'wv'); h.edge('n', 'wv'); fx = dict(wv=1); fT = dict(wv=1)
        else: h.edge('e', 'wp'); h.edge('n', 'vp'); h.edge('e', 'vp', 0); h.edge('n', 'wp', 0); fx = dict(wp=1, vp=1); fT = dict(wp=int(full[1]), vp=1)
    if 'A' in moments:
        Bc = ['b1', 'q1', 'q2', 'b2'] if qp else ['b1', 'b2']; q2_ = dict(q1=2, q2=2) if qp else {}
        A = h.state('A', part=dict(c1=2, c2=2, c3=2, c4=2, b1=2, b2=2, e=0, n=0, a1=0, np=1, x1=1, x2=0, x3=1, w=1, **q2_, **fx), unc='u',
                    active=['u', 'a1', 'e', 'n'], kind='K4', apart=0, comps=[['c1', 'c2', 'c3', 'c4'], Bc])
        fail(A, ('e', 'n'), 1); cl(A, ('x1', 'x2', 'x3', 'w', 'np'))
        if full:
            for k_ in ('e', 'n'):
                for p_ in range(3): mdl.Add(h.U[ix[k_], p_, A['t']] == 0)
                for f_ in h.free: mdl.Add(h.E[min(ix[k_], f_), max(ix[k_], f_)] == 0)
    if 'L' in moments:
        bp = dict(b1=2, b2=2) if bmode == 'B' else dict(b1=pb[0], b2=2)
        Bc = ['b1', 'q1', 'q2', 'b2'] if qp else ['b1', 'b2']; q2_ = dict(q1=2, q2=2) if qp else {}
        L = h.state('L', part=dict(c1=cp[0], c2=cp[1], c3=cp[2], e=2, x1=2, x2=2, x3=2, u=0, n=0, a1=0, np=1, w=1, **bp, **q2_, **fx), unc='c4',
                    active=['x3', 'c4', 'e', 'x1', 'x2'], kind='cyc', cyc=['x3', 'c4', 'e', 'x1', 'x2'],
                    comps=[Bc] if bmode == 'B' else [['b2']])
        cl(L, ('c1', 'c2', 'c3', 'n', 'w', 'np'))
    if 'T' in moments:
        T = h.state('T', part=dict(c1=cp[0], c2=cp[1], c3=cp[2], c4=cp[3], e=2, x1=2, x2=2, x3=2, u=0, n=0, a1=0, np=1, b1=pb[0], b2=pb[1], **(dict(q1=qp[0], q2=qp[1]) if qp else {}), **fT), unc='w',
                    active=['w', 'n', 'u', 'a1'], kind='K4', apart=0, comps=[['e', 'x1', 'x2', 'x3']])
        fail(T, ('n',), 1); cl(T, ('c1', 'c2', 'c3', 'c4', 'b1', 'b2', 'np') + (('q1', 'q2') if qp else ()))
    if 'F' in moments:
        F = h.state('F', part=dict(c1=cp[0], c2=cp[1], c3=cp[2], c4=cp[3], x1=2, x2=2, x3=2, n=2, u=0, w=0, a1=0, np=1, b1=pb[0], b2=pb[1], **(dict(q1=qp[0], q2=qp[1]) if qp else {}), **fT), unc='e',
                    active=['n', 'e', 'x1', 'x2', 'x3'], kind='cyc', cyc=['n', 'e', 'x1', 'x2', 'x3'])
        cl(F, ('c1', 'c2', 'c3', 'c4', 'b1', 'b2', 'np'))
    return h

def LEFT(M, extra=0):
    """Proposition F, the moment when np leaves (order e, np, n): the K4 {a2, a1, n, np} is active; np was bound to the
    club itself, c1 has left, the leftover is c3 c4 e x1; np has the P3-neighbours e, c4 and one entrant g (on an edge
    g h); e is adjacent to a1, n, np and not to a2. extra = 1: e has one more neighbour wd in part 0."""
    names = ['a2', 'a1', 'n', 'np', 'e', 'c3', 'c4', 'x1', 'g', 'h'] + (['wd'] if extra else [])
    h_ = Hist(names, M); ix = h_.ix; mdl = h_.m
    for a_, b_, v in (('np', 'e', 1), ('np', 'c4', 1), ('np', 'g', 1), ('np', 'c3', 0), ('np', 'x1', 0), ('np', 'h', 0),
                      ('e', 'a1', 1), ('e', 'n', 1), ('e', 'a2', 0)): h_.edge(a_, b_, v)
    part = dict(a1=0, n=0, np=0, e=2, c3=2, c4=2, x1=2, g=2, h=2)
    if extra: part['wd'] = 0; h_.edge('e', 'wd'); h_.edge('wd', 'a1', 0); h_.edge('wd', 'n', 0); h_.edge('wd', 'a2', 0)
    K = h_.state('K', part=part, unc='a2', active=['a2', 'a1', 'n', 'np'], kind='K4', apart=0, comps=[['c3', 'c4', 'e', 'x1'], ['g', 'h']])
    mdl.Add(h_.U[ix['np'], 2, 0] == 0); mdl.Add(h_.U[ix['e'], 0, 0] == 0)
    for f_ in h_.free: mdl.Add(h_.N[ix['e'], f_, 0] == 0)   # e has no further neighbour in part 0
    vn = [v for v in h_.views(K) if v['unc'] == ix['np']][0]
    mdl.Add(h_.d(vn, ix['np'], 1) == 3)                      # np is about to move to part 1
    return h_

def H2(M, c4w=1):
    """Lemma H' (no twin assumption): the mate n is bound to the club itself (n ~ c1, c4); c1 arrives at the club
    W = {a, w1, w2} of part 1, to which e is joined; c4w = 1: c4 is joined to W too (rule C'). a is about to leave for
    part 0. Moments A (E active), K (the K4 {c1, a, w1, w2}); consecutive (run with HIST_CONSEC=1)."""
    names = ['c1', 'c2', 'c3', 'c4', 'e', 'u', 'n', 'np', 'a', 'w1', 'w2']
    h = Hist(names, M); ix = h.ix; mdl = h.m
    h.edge('n', 'c1')
    for w_ in ('a', 'w1', 'w2'):
        h.edge('e', w_)
        if c4w: h.edge('c4', w_)
    A = h.state('A', part=dict(c1=2, c2=2, c3=2, c4=2, e=0, n=0, np=0, a=1, w1=1, w2=1), unc='u', active=['u', 'e', 'n', 'np'],
                kind='K4', apart=0, comps=[['c1', 'c2', 'c3', 'c4']])
    for vw in h.views(A):
        if h.names[vw['unc']] in ('e', 'n', 'np'): mdl.Add(h.d(vw, vw['unc'], 1) >= 4)
    K = h.state('K', part=dict(e=2, c2=2, c3=2, c4=2, u=0, n=0, np=0, a=1, w1=1, w2=1), unc='c1', active=['c1', 'a', 'w1', 'w2'],
                kind='K4', apart=1, comps=[['c2', 'c3', 'c4', 'e']])
    va = [v for v in h.views(K) if v['unc'] == ix['a']][0]
    mdl.Add(h.d(va, ix['a'], 0) == 3)                        # a leaves for part 0
    mdl.Add(h.CL[ix['n'], K['t']] == 1)                      # n still sits in its K3 component
    return h

def EXH(M, order, twin=(1, 1, 1, 1), L=4):
    """One moment: the path club v1..vL (L = 4) has been exhausted. e1 entered first; then, in the given order of
    positions, v_p left and r_p entered in its place. Final active cycle e1 r1 .. rL, every vertex moved; v1..vL sit in
    3-parts. Edges forced by the history: r_p ~ the occupants of the two neighbouring positions at its entry (so
    r_p ~ v_q if the neighbouring position q was replaced later); v_p v_{p+1}; e1 ~ v1, vL; r_p ~ v_p if that refill
    was a twin move (twin[p-1] = 1). Non-edges: r_p entered with exactly two P3-neighbours, v_p left with exactly two."""
    pos = list(range(1, L + 1)); when = {p: order.index(p) for p in pos}
    names = ['e1'] + [f'r{p}' for p in pos] + [f'v{p}' for p in pos]
    h = Hist(names, M); mdl = h.m; ix = h.ix
    for p in pos[:-1]: h.edge(f'v{p}', f'v{p+1}')
    for p in pos:
        for q in pos:
            if abs(p - q) > 1 and p < q: h.edge(f'v{p}', f'v{q}', 0)
    h.edge('e1', 'v1'); h.edge('e1', f'v{L}')
    for p in pos[1:-1]: h.edge('e1', f'v{p}', 0)
    for p in pos:
        if twin[p - 1]: h.edge(f'r{p}', f'v{p}')
        for q in pos:
            if q == p: continue
            if abs(p - q) == 1: h.edge(f'r{p}', f'v{q}', 1 if when[q] > when[p] else None) if when[q] > when[p] else None
            elif when[q] > when[p]: h.edge(f'r{p}', f'v{q}', 0)       # v_q was on the cycle, not next to position p, when r_p entered
    part = {f'r{p}': 2 for p in pos}; part.update({f'v{p}': None for p in pos})
    return h, part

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
    elif name == 'W': h = W(M, mb=a.get('MB', 'P4'), mpb=a.get('MPB', 'P4'), same=a.get('SAME', '0') == '1', moments=a.get('MOM', 'BKC'),
                            wpart=int(a.get('W', 1)), unmoved=tuple(x for x in a.get('UNMOVED', 'm,mp').split(',') if x), tw=a.get('TWN', '0') == '1')
    elif name == 'CAN': h = CAN(M, ux=a.get('UX', 'c1'), moments=a.get('MOM', 'ABKC' if a.get('UX', 'c1') == 'c1' else 'ABTKC'),
                              unmoved=tuple(x for x in a.get('UNMOVED', 'n,np').split(',') if x), xun=tuple(x for x in a.get('XUN', 'm,mp').split(',') if x),
                              c1part=int(a.get('C1', 1)), wpart=int(a.get('W', 0)), ncl=a.get('NCL', '0') == '1')
    elif name == 'PURE4': h = PURE4(M, last=int(a.get('LAST', 10)), s3f=a.get('S3F', 'all'), only=a['ONLY'].split('+') if 'ONLY' in a else None)
    elif name == 'CLO': h = CLO(M, mode=a.get('MODE', 'II'), cp=tuple(int(x) for x in a.get('CP', '1010')), bmode=a.get('BM', 'B'), pb=tuple(int(x) for x in a.get('PB', '11')), moments=a.get('MOM', 'ALTF'), qp=tuple(int(x) for x in a['QP']) if 'QP' in a else None, full=a.get('FULL'))
    elif name == 'LEFT': h = LEFT(M, extra=int(a.get('EXTRA', 0)))
    elif name == 'H2': h = H2(M, c4w=int(a.get('C4W', 1)))
    elif name == 'EXH':
        import itertools
        L = int(a.get('L', 4)); orders = [tuple(int(x) for x in a['ORDER'])] if 'ORDER' in a else [o for o in itertools.permutations(range(1, L + 1)) if o <= tuple(L + 1 - x for x in o)]
        tw = tuple(int(x) for x in a.get('TWIN', '1' * L)); res = {}
        for o in orders:
            out = []
            for parts in itertools.product((0, 1), repeat=L):
                if parts[0] == 1: continue
                h, part = EXH(M, o, tw, L)
                for p, pp in zip(range(1, L + 1), parts): part[f'v{p}'] = pp
                cyc = ['e1'] + [f'r{p}' for p in range(1, L + 1)]
                st = h.state('F', part=part, unc='e1', active=cyc, kind='cyc', cyc=cyc)
                for p in range(1, L + 1): h.m.Add(h.CL[h.ix[f'v{p}'], 0] == 1)
                r = h.run(kmax=int(a.get('KMAX', 2)), rounds=int(a.get('ROUNDS', 300)), quiet=True, out=a.get('OUT'))
                out.append(r)
                if r != 'INFEASIBLE' and 'ALL' not in a: break
            res[o] = out; print('order', o, out, flush=True)
        sys.exit()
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
