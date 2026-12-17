"""Last pattern for path clubs (2k >= 4 vertices) under S3F + exit rule R, uniform in k.

Club path v1 ... vL (L = 2k). Entrants p1, p2, ..., q = p_{2k-1}, z = p_{2k}, x = p_{2k+1} (exhausting).
By the Alternation Lemma: p1, q, x come from P1; p2, z from P2; x is an unmoved member of p1's sending K4 (club X).
Timeline: [pre] e1 (X sends p1) | cycle | v1 exits | ... [mid] ... | e_2k (z's K4 sends z) | cycle | vL exits |
          [mid] | final (X sends x) | exhausted cycle.
X is active at most 3 times ([L9-3part]); every activation of X is explicit. Histories:
  H1: e1, final          H2: pre, e1, final          H3: e1, mid, final     (each with X initial or not)
The mid activation sends into P2 (a mid P3-send is impossible or is itself the exhausting entry; see notes).
Each arrival into X comes from an active K4 in P2 ('K'), an active odd cycle in P3 ('T'), or is v1 / vL exiting
straight into X ('prev').
"""
import itertools, sys, json, time, os
from eng import Model

CORE = ['x', 'p1', 'z', 'p2', 'q', 'v1', 'vL']

def build(hist, init, pre_dest, mid_pos, feeds, pi1, pi2, integrity=True):
    roles = list(CORE); states = []; trans = []; fixed = []; unmoved = list(CORE)
    def new(*names):
        for nm in names:
            assert nm not in roles, nm
            roles.append(nm)
        return list(names)
    def K4state(mem, part, known=(), **kw):
        st = dict(active=[(r, part, ('K',)) for r in mem], known=[(list(mem), part)] + list(known), l6=True); st.update(kw)
        states.append(st); return len(states) - 1
    Xm = []            # current members of X
    extra_distinct = []
    def gap(): trans.append(('gap', list(Xm) + ['x']))
    def arrive(w, feed, endf=None):
        """arrival of w into X (members Xm, a K3); appends the feeder state(s) and the move.
        K: active K4 in P2.  T0: the time-0 active odd cycle of P3.  T1/T2: an odd cycle of P3 just entered by
        pW from an active K4 in P1/P2 (rule R: the exiting vertex w is a cycle-neighbour of the entrant)."""
        if feed in ('K', 'K0', 'KK', 'KT'):
            B = [w] + new(w + '_b0', w + '_b1', w + '_b2')
            kw = dict(endf=[endf + (B,)]) if endf else {}
            # second level: how B became active. K0: time 0. KK: b0 arrived from an active K4 in P1.
            # KT: b0 arrived from an active odd cycle in P3. K: unspecified.
            if feed == 'K0': assert not states
            if feed == 'KK':
                Ab = [B[1]] + new(w + '_c0', w + '_c1', w + '_c2')
                kw2 = dict(endf=[endf + (list(Ab),)]) if endf else {}
                K4state(Ab, 1, known=[([B[0], B[2], B[3]], 2), (list(Xm), 1)], **kw2)
                trans.append(('move', B[1], 1, 2, [B[0], B[2], B[3]]))
            if feed == 'KT':
                states.append(dict(active=[(B[1], 3, ('C', None))], known=[([B[0], B[2], B[3]], 2), (list(Xm), 1)]))
                trans.append(('move', B[1], 3, 2, [B[0], B[2], B[3]]))
            K4state(B, 2, known=[(list(Xm), 1)], **kw)
            trans.append(('move', w, 2, 1, list(Xm))); return B[1:]
        if feed in ('T1', 'T2'):
            pw = int(feed[1]); pW, t = new(w + '_p', w + '_t'); mates = new(w + '_a0', w + '_a1', w + '_a2')
            AW = [pW] + mates
            ef = [(w, t, [], list(AW))] + ([endf + (list(AW),)] if endf else [])
            K4state(AW, pw, known=[(list(Xm), 1)], s3f=list(AW), endf=ef)
            trans.append(('move', pW, pw, 3, [w, t])); extra_distinct.append((w, t))
            states.append(dict(active=[(pW, 3, ('C', [w, t])), (w, 3, ('C', None))], known=[(list(Xm), 1), (mates, pw)]))
        else:
            assert feed in ('T', 'T0') and (feed == 'T' or not states)
            states.append(dict(active=[(w, 3, ('C', None))], known=[(list(Xm), 1)]))
        trans.append(('move', w, 3, 1, list(Xm)))
        return None
    END_LATE = ('p1', 'z', ['p2', 'q'])     # club path after vL's exit: p1 ... z
    # ---------------- members
    if hist == 'H1':
        A1 = ['p1', 'x'] + (new('m', 'm2') if init else new('m', 'w1')); orig = [r for r in A1 if r != 'w1']
    elif hist == 'H2':
        Apre = ['p1', 'x'] + (new('d0', 'm') if init else new('d0', 'w0')); orig = [r for r in Apre if r != 'w0']
        A1 = [r for r in Apre if r != 'd0'] + new('w1')
    else:
        A1 = ['p1', 'x'] + (new('d', 'm') if init else new('d', 'w1')); orig = [r for r in A1 if r != 'w1']
    unmoved += [r for r in orig if r not in unmoved]
    fi = iter(feeds)
    # ---------------- pre block (H2)
    if hist == 'H2':
        if init: Xm[:] = []
        else:
            Xm[:] = [r for r in Apre if r != 'w0']; arrive('w0', next(fi))
        if pre_dest == '3o':
            F0 = new('f0_0', 'f0_1', 'f0_2')
            K4state(Apre, 1, known=[(F0, 2)])
            trans.append(('move', 'd0', 1, 2, F0)); Xm[:] = [r for r in Apre if r != 'd0']
            K4state(['d0'] + F0, 2, known=[(list(Xm), 1)])
        else:
            T0 = new('t0', 't1')
            K4state(Apre, 1, s3f=list(Apre), endf=[('v1', 'vL', [], list(Apre))])
            trans.append(('move', 'd0', 1, 3, T0)); Xm[:] = [r for r in Apre if r != 'd0']
            states.append(dict(active=[('d0', 3, ('C', T0))], known=[(list(Xm), 1)]))
        gap()
    # ---------------- e1
    if 'w1' in A1:
        Xm[:] = [r for r in A1 if r != 'w1']; arrive('w1', next(fi))
    s_e1 = K4state(A1, 1, s3f=list(A1), endf=[('v1', 'vL', [], list(A1))])
    trans.append(('move', 'p1', 1, 3, ['v1', 'vL'])); Xm[:] = [r for r in A1 if r != 'p1']
    # mid-before via v1 exiting straight into X
    mid_prev_v1 = hist == 'H3' and mid_pos == 'before' and feeds[-2] == 'prev'
    mid_prev_vL = hist == 'H3' and mid_pos == 'after' and feeds[-2] == 'prev'
    fin_prev_vL = feeds[-1] == 'prev'
    D1 = list(Xm) if mid_prev_v1 else new('d1_0', 'd1_1', 'd1_2')
    if mid_prev_v1: pi1 = 1
    states.append(dict(active=[('p1', 3, ('C', ['v1', 'vL'])), ('v1', 3, ('C', None)), ('vL', 3, ('C', None))],
                       known=[(list(Xm), 1)] + ([] if mid_prev_v1 else [(D1, pi1)])))
    trans.append(('move', 'v1', 3, pi1, D1))
    def mid_block(Amid, endf):
        Fm = new('fm_0', 'fm_1', 'fm_2')
        kw = dict(endf=[endf + (list(Amid),)]) if endf else {}
        states[-1]['known'].append((Fm, 2)); states[-1].update(kw) if False else None
        trans.append(('move', 'd', 1, 2, Fm)); Xm[:] = [r for r in Amid if r != 'd']
        kw2 = dict(endf=[endf + (['d'] + Fm,)]) if endf else {}
        K4state(['d'] + Fm, 2, known=[(list(Xm), 1)], **kw2)
    if mid_prev_v1:
        Amid = ['v1'] + list(Xm)
        s_v1 = K4state(Amid, 1, endf=[(None, None, ['vL'], list(Amid))])
        mid_block(Amid, None)
    else:
        s_v1 = K4state(['v1'] + D1, pi1, known=[(list(Xm), 1)] if pi1 != 1 or True else [],
                       endf=[(None, None, ['vL'], ['v1'] + D1)])
    gap()
    if hist == 'H3' and mid_pos == 'before' and not mid_prev_v1:
        new('wm'); rest = arrive('wm', feeds[-2])
        Amid = ['wm'] + list(Xm)
        K4state(Amid, 1, known=[(rest, 2)] if rest else [])
        mid_block(Amid, None); gap()
    # ---------------- e_2k
    Sz = new('s0', 's1', 's2'); A2k = ['z'] + Sz
    s_e2k = K4state(A2k, 2, known=[(list(Xm), 1)], s3f=list(A2k), endf=[('vL', 'q', ['p1', 'p2'], list(A2k))])
    trans.append(('move', 'z', 2, 3, ['vL', 'q']))
    prevL = mid_prev_vL or fin_prev_vL
    D2 = list(Xm) if prevL else new('d2_0', 'd2_1', 'd2_2')
    if prevL: pi2 = 1
    states.append(dict(active=[('z', 3, ('C', ['vL', 'q'])), ('vL', 3, ('C', ['z', 'p1'])), ('p1', 3, ('C', ['vL', 'p2'])),
                               ('q', 3, ('C', None))],
                       known=[(Sz, 2), (list(Xm), 1)] + ([] if prevL else [(D2, pi2)])))
    trans.append(('move', 'vL', 3, pi2, D2))
    Bf = None
    if fin_prev_vL:
        Af = ['vL'] + list(Xm)
    elif mid_prev_vL:
        Amid = ['vL'] + list(Xm)
        K4state(Amid, 1, endf=[END_LATE + (list(Amid),)])
        mid_block(Amid, END_LATE); gap()
    else:
        K4state(['vL'] + D2, pi2, known=[(list(Xm), 1)], endf=[END_LATE + (['vL'] + D2,)]); gap()
        if hist == 'H3' and mid_pos == 'after':
            new('wm'); rest = arrive('wm', feeds[-2], END_LATE)
            Amid = ['wm'] + list(Xm)
            K4state(Amid, 1, known=[(rest, 2)] if rest else [], endf=[END_LATE + (list(Amid),)])
            mid_block(Amid, END_LATE); gap()
    if not fin_prev_vL:
        new('wf'); Bf = arrive('wf', feeds[-1], END_LATE); Af = ['wf'] + list(Xm)
    assert 'x' in Af and len(Af) == 4
    kB = [(Bf, 2)] if Bf else []
    s_f = K4state(Af, 1, known=kB, s3f=list(Af), endf=[END_LATE + (list(Af),)])
    states[s_f]['slot'] = [('x', 'vL')]          # x refills the slot vL left (vL's cycle neighbours were z and p1)
    trans.append(('move', 'x', 1, 3, ['p1', 'z']))
    states.append(dict(active=[('x', 3, ('C', ['p1', 'z'])), ('p1', 3, ('C', ['x', 'p2'])), ('z', 3, ('C', ['q', 'x'])),
                               ('p2', 3, ('C', None)), ('q', 3, ('C', None))],
                       known=[([r for r in Af if r != 'x'], 1)] + kB))
    if os.environ.get('DEADEX'): states[-1]['dead_exits'] = ['x', 'p1', 'z', 'p2', 'q']
    # ---------------- fixed parts (uniform in k >= 2)
    S = len(states)
    for s in range(S):
        if s <= s_f: fixed.append(('x', s, 1))
        if s <= s_e1: fixed += [('p1', s, 1), ('v1', s, 3)]
        if s <= s_v1: fixed += [('p2', s, 2), ('q', s, 1)]
        if s <= s_e2k: fixed += [('z', s, 2), ('vL', s, 3)]
        if s >= s_e2k: fixed += [('p2', s, 3), ('q', s, 3), ('p1', s, 3)]
    # club-path integrity (the club is an induced path; before e1 it is untouched and all unmoved)
    if integrity:
        for s in range(S):
            sub = states[s].setdefault('p3sub', [])
            if s <= s_e1: sub += [('v1', None, 1, True), ('vL', None, 1, True)]
            if s == s_v1: sub += [('p1', ['vL'], None, False)]
            if s == s_e2k: sub += [('vL', ['p1'], None, False), ('p1', ['vL', 'p2'], None, False), ('q', None, 1, False)]
            if s_e2k + 2 <= s <= s_f: sub += [('p1', ['p2'], None, False), ('z', ['q'], None, False)]
    distinct = list(itertools.combinations(CORE, 2)) + extra_distinct
    nonedges = [('v1', 'vL'), ('p1', 'z')]
    if os.environ.get('TNEQZ'): nonedges += [('x', 'v1'), ('x', 'vL')]   # experiment: x not attached to the club at e1
    return dict(roles=roles, states=states, trans=trans, fixed=fixed, distinct=distinct, nonedges=nonedges,
                unmoved=unmoved, initial=init or 'T0' in feeds or 'K0' in feeds)

def instances():
    KT = ('K', 'T'); FIN = ('K', 'T', 'prev')
    for init in (False, True):
        for wf in FIN:
            for w1 in ([()] if init else [(a,) for a in KT]):
                yield ('H1', init, None, None, w1 + (wf,))
        for pd in ('3o', 'P3o'):
            for wf in FIN:
                for w1 in KT:
                    for w0 in ([()] if init else [(a,) for a in KT]):
                        yield ('H2', init, pd, None, w0 + (w1, wf))
        for pos in ('before', 'after'):
            for wm in FIN:
                for wf in FIN:
                    if pos == 'after' and wf == 'prev': continue
                    if pos == 'before' and wm == 'prev' and False: pass
                    for w1 in ([()] if init else [(a,) for a in KT]):
                        yield ('H3', init, None, pos, w1 + (wm, wf))

def expand(inst):
    hist, init, pd, pos, feeds = inst
    f1 = (1,) if (hist == 'H3' and pos == 'before' and feeds[-2] == 'prev') else (1, 2)
    f2 = (1,) if (feeds[-1] == 'prev' or (hist == 'H3' and pos == 'after' and feeds[-2] == 'prev')) else (1, 2)
    for a in f1:
        for b in f2: yield inst + (a, b)

def run(full, tl=300, flags=None, workers=2):
    kw = build(*full)
    if os.environ.get('DEADEX'): flags = dict(flags or {}, relaxed=True)
    if os.environ.get('ROT'): flags = dict(flags or {}, rot=True)
    if os.environ.get('SWAP'): flags = dict(flags or {}, swap=True)
    if os.environ.get('F6'): flags = dict(flags or {}, f6=True)
    if os.environ.get('SLOT'): flags = dict(flags or {}, slot=True)
    return Model(flags=flags, **kw).solve(tl, workers)

if __name__ == '__main__':
    allx = [f for i in instances() for f in expand(i)]
    si, sk = map(int, (sys.argv[1] if len(sys.argv) > 1 else '0/1').split('/'))
    print('instances', len(allx), flush=True)
    for k, full in enumerate(allx):
        if k % sk != si: continue
        t0 = time.time(); r, w = run(full, workers=1)
        print(k, full, r, f'{time.time()-t0:.0f}s', flush=True)
        if w: json.dump(dict(inst=full, wit=w), open(f'sat_{k}.json', 'w'))


def refine(full):
    """split every unspecified P3 feeder 'T' into T0 (first event only) / T1 / T2"""
    hist, init, pd, pos, feeds, a, b = full
    first_is_arrival = not init
    opts = []
    for j, f in enumerate(feeds):
        if f != 'T': opts.append((f,))
        elif j == 0 and first_is_arrival: opts.append(('T0', 'T1', 'T2'))
        else: opts.append(('T1', 'T2'))
    for fs in itertools.product(*opts): yield (hist, init, pd, pos, fs, a, b)


def refine2(full):
    """split every unspecified K4 feeder 'K' into K0 (first event only) / KK / KT"""
    hist, init, pd, pos, feeds, a, b = full
    opts = []
    for j, f in enumerate(feeds):
        if f != 'K': opts.append((f,))
        elif j == 0 and not init: opts.append(('K0', 'KK', 'KT'))
        else: opts.append(('KK', 'KT'))
    for fs in itertools.product(*opts): yield (hist, init, pd, pos, fs, a, b)
