"""k2x.py: exhaustion of a K2 club of P3, club-local, with the three sending K4s named.  No assumption on the
rest of P3: any other vertex may sit in a 3-part or be hidden in P3 (a float of hist.py), so long cycles are allowed.

Z = {a, b}; e1 enters, a leaves, e2 enters, b leaves, e3 enters (the exhausting entry).  e1 comes from part 0.
Two entrants with the same origin part are K4-mates, so the origin parts are 001 (pattern I), 010 (II) or 011 (III);
000 is one club sending three times, excluded by hand (docs/archive/LEMMA9_AUDIT.md).  So one club R (the "repeated" club)
sends two of the entrants, at moments m1 < m2, and another club S sends the third, at moment ms:

    I    R = X in part 0 sends e1, e2 (moments 1, 2);  S in part 1 sends e3
    II   R = X in part 0 sends e1, e3 (moments 1, 3);  S in part 1 sends e2
    III  R = Y in part 1 sends e2, e3 (moments 2, 3);  S in part 0 sends e1

R at m1 = {e, e', g1, g2};  R at m2 = {e', g1, g2, w1} (j = 1 arrival in between) or {e', g1, w1, w2} (j = 2: g2,
unmoved at m1, has left; then m1 is the first activation of R and g1 is its arrival).  j = 3 would be a fourth
activation of R.  S at ms = {e'', s1, s2, s3}.

Hand inputs (all in docs/archive/LEMMA9_AUDIT.md): no 3-part club is active four times; a club that has sent two vertices
into the same K2 club is never active again (used in pattern I: the members of R at moment 2 stay; switch off with
D4=0); every sending K4 contains a moved vertex (start convention); S3F fails at each sending K4, so each unmoved
member has at least 4 neighbours in the other 3-part.

Identifications: a role of R may be the vertex a or b (after its exit) or a member of S, and a member of S may be
a, b or the member g2 that left R; every coincidence that the order of events allows is enumerated (function
instances), everything else is a different vertex.  Six states: the K4 and the triangle at each of the 3 entries.

Run:  python3 k2x.py [PAT=I,II,III] [EXTRA=2] [TL=60] [ROUNDS=0] [ONLY=idx,..] [D4=1]
ROUNDS=0: facts only (round 0).  ROUNDS=n: CEGAR with exchanges and the catalogue on those not refuted at once.
"""
import sys, os, itertools, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from hist import Hist
PAT = {'I': dict(o=(0, 0, 1), rep=(1, 2), ms=3), 'II': dict(o=(0, 1, 0), rep=(1, 3), ms=2), 'III': dict(o=(0, 1, 1), rep=(2, 3), ms=1)}

def instances(pat):
    cfg = PAT[pat]; o = cfg['o']; m1, m2 = cfg['rep']; ms = cfg['ms']; pR = o[m1 - 1]; pS = o[ms - 1]; out = []
    for j in (1, 2):
        for da, db in itertools.product((0, 1), repeat=2):
            optG = ['own'] + (['a'] if m1 >= 2 and da == pR else []) + (['s'] if ms < m1 else [])
            optW = ['own'] + (['a'] if m1 == 1 and da == pR else []) + (['b'] if m2 == 3 and db == pR else []) + (['s'] if ms < m2 else [])
            if j == 1: Gs = [g for g in itertools.combinations_with_replacement(optG, 2)]
            else: Gs = [(g1, g2) for g1 in optG for g2 in ['own'] + (['s'] if m1 < ms else [])]
            Ws = [w for w in itertools.combinations_with_replacement(optW, j)]
            for g in Gs:
                for w in Ws:
                    lab = list(g) + list(w)
                    if lab.count('a') > 1 or lab.count('b') > 1 or lab.count('s') > 3: continue
                    sa = [False] + ([True] if ms >= 2 and da == pS and 'a' not in lab else [])
                    sb = [False] + ([True] if ms == 3 and db == pS and 'b' not in lab else [])
                    for Sa in sa:
                        for Sb in sb:
                            if lab.count('s') + Sa + Sb > 3: continue
                            out.append(dict(pat=pat, j=j, da=da, db=db, g=g, w=w, Sa=Sa, Sb=Sb))
    return out

def build(I, extra=2, d4=True, rule=None, link=True, name='', ng=10, lam=True, do=True, gf=True, mid=None, xb=False, club=None):
    pat = I['pat']; cfg = PAT[pat]; o = cfg['o']; m1, m2 = cfg['rep']; ms = cfg['ms']; pR = o[m1 - 1]; pS = o[ms - 1]; j = I['j']
    ent = {1: 'e1', 2: 'e2', 3: 'e3'}; sfree = ['s1', 's2', 's3']; Sm = (['a'] if I['Sa'] else []) + (['b'] if I['Sb'] else [])
    um = {}                                           # (vertex, moment) -> True / False / 'var'
    def role(r, lab, t, u):
        if lab == 's':
            v = sfree.pop(0); Sm.append(v)
            um[v, ms] = True if ms < t else False     # a member of S that later moves to R / the leaver of R arriving at S
            um[v, t] = (False if ms < t else True)
        elif lab in ('a', 'b'): v = lab; um[v, t] = False
        else: v = r; um[v, t] = u
        return v
    if j == 1:
        g1 = role('g1', I['g'][0], m1, 'var'); g2 = role('g2', I['g'][1], m1, 'var'); w1 = role('w1', I['w'][0], m2, False)
        R1 = [ent[m1], ent[m2], g1, g2]; R2 = [ent[m2], g1, g2, w1]; W = [w1]
        for g in (g1, g2): um[g, m2] = um[g, m1]
    else:
        g1 = role('g1', I['g'][0], m1, False); g2 = role('g2', I['g'][1], m1, True)
        w1 = role('w1', I['w'][0], m2, False); w2 = role('w2', I['w'][1], m2, False)
        R1 = [ent[m1], ent[m2], g1, g2]; R2 = [ent[m2], g1, w1, w2]; W = [w1, w2]; um[g1, m2] = False
    while len(Sm) < 3:
        v = sfree.pop(0); Sm.append(v); um[v, ms] = 'var'
    for v in Sm:
        if v in ('a', 'b'): um[v, ms] = False
    E = {m1: R1, m2: R2, ms: [ent[ms]] + Sm}
    others = sorted({v for t in E for v in E[t]} - {'a', 'b', 'e1', 'e2', 'e3'})
    # xb: the club b joins, with three vertices of its own (b1, b2, b3).  Only for cases in which no listed role can be
    # in that club: b is not in the third sending K4, and R and S are not in b's part or are known not to be its club.
    BB = ['b1', 'b2', 'b3'] if xb else []
    if xb: assert 'b' not in E[3] and 'b' not in E[2]
    others = others + BB
    # club: a and b join the same club C of part da = db.  KA = {a, c1, c2, c3} right after the first triangle; c1,
    # unmoved, leaves.  Variant i: nothing else happens to C before b arrives, KB = {b, a, c2, c3}.  Variant ii: one
    # more arrival c4 in between (KM = {c4, a, c2, c3}, c2 leaves), KB = {b, a, c3, c4}; then c1, c2, c3 are all
    # unmoved at KA, since b's arrival is at most the third activation of C.  ids: listed roles that are c1, c2 or c3.
    CA = calpha = None
    if club:
        var = club['var']; assert I['da'] == I['db'] and 'a' not in E[2] + E[3] and 'b' not in E[3]
        CA = ['c1', 'c2', 'c3']
        for r, i in club.get('ids', {}).items():
            assert r in others, r
            CA[i - 1] = r
        calpha = 'c4' if var == 'ii' else None
        others = others + [x for x in CA if x not in others] + ([calpha] if calpha else [])
    # kc (variant i): C is active a third time before the third entry: KC = {x, a, b, c3}, x a new arrival (or the listed
    # role xid), after KB (kc='pre': before the activation in between `mid`, kc='post': after it); c2 left at KB, c3
    # leaves at KC, so c1, c2, c3 are all unmoved at KA.  noc3: C is not active between KB and the third entry.
    XC = None
    if club and club.get('kc'):
        assert club['var'] == 'i'
        XC = club.get('xid', 'x'); assert XC == 'x' or XC in others
        if XC not in others: others = others + [XC]
    # kd (variant i): c1 leaves by S3F and joins a club D of the other 3-part; KD = {c1, q1, q2, q3} is the partition right
    # after KA.  q1, unmoved, leaves: by S3F to a's part (not next to a: that would be an activation of C), else into P3.
    # qids: listed roles that are q1, q2 or q3.
    QD = None
    if club and club.get('kd'):
        assert club['var'] == 'i'
        QD = ['q1', 'q2', 'q3']
        for r, i in club.get('qids', {}).items():
            assert r in others and r not in CA, r
            QD[i - 1] = r
        others = others + [x for x in QD if x not in others]
    # name='e': every neighbour of e1, e2, e3 is a named vertex (a role, or one of ng ghosts: further vertices of G that
    # may sit in any part at any moment, or be absent).  Outside its three mates, a, b and the other entrants an
    # entrant has 4 neighbours, so 10 ghosts are enough for the three entrants.  name='eab': also a and b (23 ghosts).
    ghosts = [f'x{i}' for i in range(ng)] if name else []
    dog = ['o1', 'o2', 'o3'] if do else []              # ghosts that may stand for members that left a club before its listed moment
    names = ['a', 'b', 'e1', 'e2', 'e3'] + others + ghosts + dog
    h = Hist(names, len(names) + extra, ghosts=[g_ for g_ in (ghosts, dog) if g_]); ix = h.ix; m = h.m     # two kinds of ghosts
    ghosts = ghosts + dog
    named = {'e': ['e1', 'e2', 'e3'], 'eab': ['e1', 'e2', 'e3', 'a', 'b'], '': []}.get(name, name.split('+'))    # or a list: NAME=e1+e3
    for v in named:
        m.Add(h.UT[ix[v]] == 0)
        for k in h.free: m.Add(h.E[ix[v], k] == 0)
    da, db = I['da'], I['db']
    fixed = {1: dict(a=2, b=2, e2=o[1], e3=o[2]), 2: dict(a=da, b=2, e1=2, e3=o[2]), 3: dict(a=da, b=db, e1=2, e2=2)}
    comp = {1: ['a', 'b'], 2: ['e1', 'b'], 3: ['e1', 'e2']}
    st = {}; cons = {}
    # consecutive partitions: when a (or b) is the arrival that triggers the next sending K4, that K4 is active right
    # after the exit.  Otherwise the club that a (b) joined has had another arrival since.
    if link:
        def later(club_t, who):                       # some other member of the K4 at club_t arrived after `who`: it was not there one partition earlier
            return [v for v in E[club_t] if v not in ('a', 'b', 'e1', 'e2', 'e3') and v != who and um[v, club_t] is not True]
        if 'a' in E[2]: cons[2] = ('a', later(2, 'a'))
        if 'b' in E[3]: cons[3] = ('b', later(3, 'b'))
    # mid (j = 2 only): the activation of R between its two sends, placed after the listed moment `mid`.  The K4 is
    # {w1, e', g1, g2}; g2, unmoved, leaves: by S3F to the other 3-part, or into P3 if S3F fails for g2 and e'.
    if mid is not None:
        assert j == 2 and I['w'] == ('own', 'own') and m1 <= mid < m2, 'mid needs two new arrivals'
        cons = {}
    for t in (1, 2, 3):
        part = dict(fixed[t])
        for v in ghosts: part[v] = '?'
        for v in others:
            if v in E[t]: part[v] = o[t - 1]
            elif d4 and pat == 'I' and t == 3 and v in R2: part[v] = pR      # R is never active after its second send
            else: part[v] = '?'
        for v in E[t]:
            if v in ('a', 'b'): assert part[v] == o[t - 1], (I, v, t)
        if QD and t == 1:                               # D's members at KD were in D's part at the first triangle (two moves earlier)
            for v in QD:
                assert part[v] in ('?', 1 - da), (v, part[v])
                part[v] = 1 - da
        e = ent[t]
        cl = None
        if t in cons:
            cl = m.NewBoolVar(f'consec{t}'); cons[t] = cons[t] + (cl,)
        if club and club.get('chain') == t: cl = True               # this sending K4 is active right after the previous listed K4
        st['K', t] = h.state(f'K{t}', part=part, unc=e, active=E[t], kind='K4', apart=o[t - 1], comps=[comp[t]], consec=cl)
        st['T', t] = h.state(f'T{t}', part=part, unc=e, active=[e] + comp[t], kind='cyc', cyc=[e] + comp[t], same=f'K{t}')
        if xb and t == 2:                               # right after the second triangle: b uncoloured, e2 in P3
            pb = dict(part); pb['e2'] = 2; del pb['b']
            for v in BB: pb[v] = I['db']
            st['K', 'B'] = h.state('KB', part=pb, unc='b', active=['b'] + BB, kind='K4', apart=I['db'], comps=[['e1', 'e2']], consec=True)
        if club and t == 1:                             # right after the first triangle: a uncoloured, e1 in P3
            pa = dict(part); pa['e1'] = 2; del pa['a']
            for v in CA: pa[v] = da
            st['K', 'A'] = h.state('KA', part=pa, unc='a', active=['a'] + CA, kind='K4', apart=da, comps=[['e1', 'b']], consec=True)
            if QD:
                pd = dict(pa); pd['a'] = da; del pd[CA[0]]
                st['K', 'D'] = h.state('KD', part=pd, unc=CA[0], active=[CA[0]] + QD, kind='K4', apart=1 - da, comps=[['e1', 'b']], consec=True)
            if calpha:
                # KM copies the fixed parts of the first moment: sound only while R (or S in pattern III) is not active
                # between the first and the second entry (referee report 6 K2, finding 2)
                assert mid != 1 and pat != 'III', 'KM would inherit parts that may have changed'
                pm = dict(pa); pm['a'] = da; del pm[CA[1]]; pm[calpha] = da; pm[CA[0]] = '?'
                st['K', 'M'] = h.state('KM', part=pm, unc=CA[1], active=[CA[1], 'a', CA[2], calpha], kind='K4', apart=da, comps=[['e1', 'b']])
        if club and t == 2:                             # right after the second triangle: b uncoloured, e2 in P3
            pb = dict(part); pb['e2'] = 2; del pb['b']; yy = [CA[1], CA[2]] if not calpha else [CA[2], calpha]
            for v in yy: pb[v] = db
            st['K', 'B'] = h.state('KB', part=pb, unc='b', active=['b', 'a'] + yy, kind='K4', apart=db, comps=[['e1', 'e2']], consec=True)
        def kc_state(base):
            pc = dict(base); pc['b'] = db; pc['e2'] = 2; pc[CA[2]] = da; pc.pop(XC)
            if pat != 'I':                              # KC is later than the second entry: the members of S may have left by then
                for v in E[2]:                          # (in pattern I the K4 of the second entry is R, which is never active again)
                    if v in others and v != XC: pc[v] = '?'
            st['K', 'C'] = h.state('KC', part=pc, unc=XC, active=[XC, 'a', 'b', CA[2]], kind='K4', apart=da, comps=[['e1', 'e2']])
        if XC and t == 2 and club['kc'] == 'pre': kc_state(part)
        if mid == t:
            act = [g2, ent[m2], g1, w1]; part = dict(a=da, b=2 if mid < 2 else db, e1=2)
            if 'e2' not in act: part['e2'] = o[1] if mid < 2 else 2
            if 'e3' not in act: part['e3'] = o[2]
            for v in ghosts: part[v] = '?'
            for v in others:
                if v == g2: continue
                part[v] = pR if v in act else '?'
            part[ent[m2]] = pR
            st['K', 'd'] = h.state('Kd', part=part, unc=g2, active=act, kind='K4', apart=pR, comps=[['e1', 'b'] if mid < 2 else ['e1', 'e2']],
                                   consec=True if club and club.get('chain') == 'd' else None)
            if XC and t == 2 and club['kc'] == 'post':
                pp = dict(part); pp[g2] = '?'; kc_state(pp)
    def view(s, v): return [w for w in h.views(s) if w['unc'] == ix[v]][0]
    uv = {}
    def U(v, t):
        x = um[v, t]
        if x != 'var': return x
        if v not in uv: uv[v] = m.NewBoolVar(f'um_{v}')
        return uv[v]
    for t in (1, 2, 3):
        e = ent[t]; K = st['K', t]
        m.Add(h.d(view(K, e), ix[e], 1 - o[t - 1]) >= 4)                        # S3F fails for the entrant
        mem = [v for v in E[t] if v != e]
        if t == m1: mem_um = [True if v == ent[m2] else U(v, t) for v in mem]
        else: mem_um = [U(v, t) for v in mem]
        for v, x in zip(mem, mem_um):                                           # ... and for every unmoved member
            if x is False: continue
            c = m.Add(h.d(view(K, v), ix[v], 1 - o[t - 1]) >= 4)
            if x is not True: c.OnlyEnforceIf(x)
        if all(x is not False for x in mem_um):                                 # start convention: a moved member
            vs = [x for x in mem_um if x is not True]
            if vs: m.AddBoolOr([x.Not() for x in vs])
            else: m.AddBoolOr([])
    for t, (who, lat, cl) in cons.items():          # not consecutive: a later arrival, moved by t and absent from that part at t - 1
        alts = [cl]; tp = st['K', t - 1]['t']
        for v in lat:
            x = U(v, t); b_ = m.NewBoolVar(''); pv = st['K', t - 1]['part'].get(ix[v])
            if pv != '?' and pv == o[t - 1]: continue                           # it was already there
            away = [h.FP[ix[v], tp][o[t - 1]].Not()] if pv == '?' else []
            m.AddBoolAnd(([] if x is False else [x.Not()]) + away).OnlyEnforceIf(b_); alts.append(b_)
        m.AddBoolOr(alts)
    if rule in ('PP', 'AP'):                         # a rule for the exit from a triangle, relative to the origin part of its entrant
        for T, z, dz, oe in ((st['T', 1], 'a', da, o[0]), (st['T', 2], 'b', db, o[1])):
            if rule == 'PP' and dz != oe: m.Add(h.d(view(T, z), ix[z], oe) >= 4)        # ping-pong side preferred
            if rule == 'AP' and dz == oe: m.Add(h.d(view(T, z), ix[z], 1 - oe) >= 4)    # the other side preferred
    # the last arrival at a sending K4 still has its previous home: exactly 3 neighbours in the other 3-part (it left a
    # K4 there) or exactly 2 in P3 (it left an odd cycle)
    for t in (1, 2, 3):
        alts = []
        for v in E[t]:
            if v == ent[t] or (t == m1 and v == ent[m2]): continue
            x = U(v, t)
            if x is True: continue
            vv = view(st['K', t], v); b_ = m.NewBoolVar('')
            c3 = h.eq(h.d(vv, ix[v], 1 - o[t - 1]), 3); c2 = h.eq(h.d(vv, ix[v], 2), 2)
            m.AddBoolOr([c3, c2]).OnlyEnforceIf(b_)
            if x is not False: m.AddImplication(b_, x.Not())
            alts.append(b_)
        if gf: m.AddBoolOr(alts)
    # departed originals.  A sending K4 with k moved members is the k-th activation of its club, so k - 1 members of
    # the original K3 have left.  Such a vertex c is adjacent to the entrant and to every unmoved member, to the other
    # departed ones and to an arrival; it is not in P3 (it would be a P3-neighbour of the entrant, and those are the two
    # vertices of the component, taken care of by the pattern), so it sits in the other 3-part, in a full club, and
    # never moves again.  For the club R this is asked at its first moment, for S at its moment.
    if do:
        sel = {}
        for t in (m1, ms):
            mem = [v for v in E[t] if v != ent[t]]; q = 1 - o[t - 1]; K = st['K', t]; tt = K['t']
            ums = [True if (t == m1 and v == ent[m2]) else U(v, t) for v in mem]
            moved = [(v, x) for v, x in zip(mem, ums) if x is not True]
            kk = sum((1 if x is False else 1 - x) for v, x in moved)
            cands = [c for c in others + dog if c not in E[t]]
            row = []
            for c in cands:
                pc = K['part'].get(ix[c])
                if pc != '?' and pc != q: continue
                b_ = m.NewBoolVar(f'do_{t}_{c}'); sel[t, c] = b_; row.append(b_)
                if pc == '?': m.AddImplication(b_, h.FP[ix[c], tt][q])
                m.AddImplication(b_, h.E[ix[c], ix[ent[t]]])
                for v, x in zip(mem, ums):
                    if x is True: m.AddImplication(b_, h.E[ix[c], ix[v]])
                    elif x is not False: m.AddBoolOr([b_.Not(), x.Not(), h.E[ix[c], ix[v]]])
                near = []
                for v, x in moved:
                    n_ = m.NewBoolVar(''); m.AddImplication(n_, h.E[ix[c], ix[v]])
                    if x is not False: m.AddImplication(n_, x.Not())
                    near.append(n_)
                m.AddBoolOr([b_.Not()] + near)
                for s_ in h.states:                                # it has moved by t: same place afterwards; before, there or still in the club
                    pv = s_['part'].get(ix[c])
                    if s_['t'] > tt:
                        if pv == '?': m.AddImplication(b_, h.FP[ix[c], s_['t']][q])
                        elif pv != q: m.Add(b_ == 0)
                    elif s_['t'] < tt and pv == '?': m.AddImplication(b_, h.FP[ix[c], s_['t']][2].Not())
                    if (ix[c], s_['t']) in h.CL and c in dog:
                        m.AddBoolOr([b_.Not(), h.CL[ix[c], s_['t']]] + ([h.FP[ix[c], s_['t']][2]] if pv == '?' else []))
            for b1, b2 in itertools.combinations([c for c in cands if (t, c) in sel], 2):
                m.AddBoolOr([sel[t, b1].Not(), sel[t, b2].Not(), h.E[ix[b1], ix[b2]]])
            m.Add(sum(row) == kk - 1)
        for g in dog:                                               # a ghost of this kind is there only if it is used
            m.AddBoolOr([h.present[ix[g]].Not()] + [sel[t, g] for t in (m1, ms) if (t, g) in sel])
    if mid is not None:
        Kd = st['K', 'd']; nxt = st['K', mid + 1]; q = 1 - pR; eo = ent[m2]
        if (ix[w2], Kd['t']) in h.FP: m.Add(h.FP[ix[w2], Kd['t']][pR] == 0)        # w2 has not arrived yet
        c3 = h.eq(h.d(view(Kd, g2), ix[g2], q), 3); pn = nxt['part'].get(ix[g2])
        if pn == '?':
            m.AddImplication(c3, h.FP[ix[g2], nxt['t']][q]); m.AddImplication(c3.Not(), h.FP[ix[g2], nxt['t']][2])
        else: m.Add(c3 == (1 if pn == q else 0))
        m.Add(h.d(view(Kd, eo), ix[eo], q) >= 4).OnlyEnforceIf(c3.Not())
        vw1 = view(Kd, w1)                                                      # w1 is the last arrival there
        m.AddBoolOr([h.eq(h.d(vw1, ix[w1], q), 3), h.eq(h.d(vw1, ix[w1], 2), 2)])
    m.Add(h.d(view(st['T', 1], 'a'), ix['a'], da) == 3)                         # the exits
    m.Add(h.d(view(st['T', 2], 'b'), ix['b'], db) == 3)
    # Lemma lambda (start with the fewest degree-8 vertices in P3): every vertex that enters P3 has degree 9 (S3F fails
    # at its K4), so the number of degree-8 vertices in P3 never goes up, and no degree-8 vertex ever leaves P3.
    # Hence every vertex that is in P3 at one moment and in a 3-part at another has degree 9.
    def deg9(v): m.Add(sum(h.E[ix[v], k] for k in h.V if k != ix[v]) + h.UT[ix[v]] == 9)
    def p3_and_out(v):                                # literal: v is hidden in P3 at some listed moment and in a 3-part at another
        ts = sorted({s_['t'] for s_ in h.states if (ix[v], s_['t']) in h.FP and s_['part'].get(ix[v]) == '?'})
        fx = [s_['part'].get(ix[v]) for s_ in h.states if s_['part'].get(ix[v]) not in ('?', None)]
        hid = m.NewBoolVar(''); m.AddMaxEquality(hid, [h.FP[ix[v], t][2] for t in ts] or [m.NewConstant(0)])
        if any(x in (0, 1) for x in fx): out3 = m.NewConstant(1)
        else:
            out3 = m.NewBoolVar(''); m.AddMaxEquality(out3, [h.FP[ix[v], t][p] for t in ts for p in (0, 1)] or [m.NewConstant(0)])
        b_ = m.NewBoolVar(''); m.AddBoolAnd([hid, out3]).OnlyEnforceIf(b_); m.AddBoolOr([hid.Not(), out3.Not(), b_]); return b_
    if lam:
        for v in ('a', 'b', 'e1', 'e2', 'e3'): deg9(v)
    gch = {}
    for v in ghosts: gch[v] = h.traj(v)
    if club:
        KA = st['K', 'A']; KB = st['K', 'B']; q = 1 - da; nms = [x['name'] for x in h.states]
        ua = {v: (True if (i == 0 or calpha or XC or not v.startswith('c')) else m.NewBoolVar(f'um_{v}')) for i, v in enumerate(CA)}
        vs = [ua[v] for v in CA[1:] if ua[v] is not True]
        if len(vs) == 2: m.AddBoolOr(vs)                                        # the K4 at b's arrival has an unmoved vertex
        for v in CA: h.traj(v, um=ua[v], at='KA')
        def leave(S, v, unm):
            # v, unmoved, leaves the K4 of state S: to the other 3-part if it has exactly 3 neighbours there (S3F), and
            # otherwise into P3, and then S3F fails for every unmoved member
            N = h.states[nms.index(S['name']) + 1]; c3 = h.eq(h.d(view(S, v), ix[v], q), 3); pn = N['part'].get(ix[v])
            if pn == '?':
                m.AddImplication(c3, h.FP[ix[v], N['t']][q]); m.AddImplication(c3.Not(), h.FP[ix[v], N['t']][2])
            elif pn is not None: m.Add(c3 == (1 if pn == q else 0))
            for u, x in unm:
                if x is not False: m.Add(h.d(view(S, u), ix[u], q) >= 4).OnlyEnforceIf([c3.Not()] + ([] if x is True else [x]))
        leave(KA, CA[0], [(v, ua[v]) for v in CA[1:]])
        if calpha:
            KM = st['K', 'M']; leave(KM, CA[1], [(CA[2], True)]); leave(KB, CA[2], [])
            for s_ in h.states:                                                 # c4 arrives at KM and stays
                if s_['t'] < KM['t'] and (ix[calpha], s_['t']) in h.FP: m.Add(h.FP[ix[calpha], s_['t']][da] == 0)
            h.traj(calpha, um=False, at='KM')
            va = view(KM, calpha); m.AddBoolOr([h.eq(h.d(va, ix[calpha], q), 3), h.eq(h.d(va, ix[calpha], 2), 2)])
        if club.get('kb'): leave(KB, club['kb'], [(v, ua[v]) for v in CA[1:] if v != club['kb']])
        if club.get('noc3'):                                                      # one of c2, c3 is still in C at the third entry
            K3s = st['K', 3]; m.AddBoolOr([h.FP[ix[v], K3s['t']][da] for v in CA[1:] if K3s['part'].get(ix[v]) == '?'])
        if XC:
            KC = st['K', 'C']; c2n, c3n = CA[1], CA[2]; KO = set(os.environ.get('K2X_KCOFF', '').split(','))    # switches, to trace a refutation
            if 'lb' not in KO: leave(KB, c2n, [(c3n, True)])                      # c2 leaves at KB, c3 at KC
            for s_ in h.states:
                if 'c2' not in KO and s_['t'] > KB['t'] and (ix[c2n], s_['t']) in h.FP: m.Add(h.FP[ix[c2n], s_['t']][da] == 0)
                if 'c3' not in KO and s_['t'] > KC['t'] and (ix[c3n], s_['t']) in h.FP: m.Add(h.FP[ix[c3n], s_['t']][da] == 0)
                if 'xa' not in KO and s_['t'] < KC['t'] and (ix[XC], s_['t']) in h.FP: m.Add(h.FP[ix[XC], s_['t']][da] == 0)      # x arrives at KC
                if 'xa' not in KO and s_['t'] < KC['t'] and s_['part'].get(ix[XC]) == da: m.AddBoolOr([])
            if 'c3t' not in KO: h.traj(c3n, um=True, at='KC')
            if 'lc' not in KO: leave(KC, c3n, [])
            if 'xt' not in KO: h.traj(XC, um=False, at='KC')
            vx = view(KC, XC)
            if 'xh' not in KO: m.AddBoolOr([h.eq(h.d(vx, ix[XC], q), 3), h.eq(h.d(vx, ix[XC], 2), 2)])        # x still has its previous home
        if club.get('c1p3'): m.Add(h.d(view(KA, CA[0]), ix[CA[0]], q) >= 4)      # c1 enters P3 (S3F fails for it)
        if QD:
            KD = st['K', 'D']; q1 = QD[0]; N = h.states[nms.index('KD') + 1]
            uq = {v: (True if (i == 0 or not v.startswith('q')) else m.NewBoolVar(f'um_{v}')) for i, v in enumerate(QD)}
            for v in QD: h.traj(v, um=uq[v], at='KD')
            m.Add(h.d(view(KA, CA[0]), ix[CA[0]], q) == 3)                         # c1 moves by S3F
            c3q = h.eq(h.d(view(KD, q1), ix[q1], da), 3); pn = N['part'].get(ix[q1])
            if pn == '?':
                m.AddImplication(c3q, h.FP[ix[q1], N['t']][da]); m.AddImplication(c3q.Not(), h.FP[ix[q1], N['t']][2])
            elif pn is not None: m.Add(c3q == (1 if pn == da else 0))
            m.AddImplication(c3q, h.E[ix[q1], ix['a']].Not())                      # variant i: C is not active before b arrives
            for u in QD[1:]:
                if uq[u] is not False: m.Add(h.d(view(KD, u), ix[u], da) >= 4).OnlyEnforceIf([c3q.Not()] + ([] if uq[u] is True else [uq[u]]))
    if xb:                                                                      # b's club is not exhausted by b's arrival
        ub = {v: m.NewBoolVar(f'um_{v}') for v in BB}; m.AddBoolOr(list(ub.values()))
        for v in BB: h.traj(v, um=ub[v], at='KB')
    for v in others:                                                            # one move per vertex
        for t in (1, 2, 3):
            if (v, t) in um: h.traj(v, um=U(v, t), at=f'K{t}')
        if not any((v, t) in um for t in (1, 2, 3)): h.traj(v)
    for w in W:                                                                 # an arrival was not in R's part before
        if w in ('a', 'b'): continue
        for t in (1, 2, 3):
            if t <= m1 and (ix[w], st['K', t]['t']) in h.FP: m.Add(h.FP[ix[w], st['K', t]['t']][pR] == 0)
    if j == 2 and (ix[g2], st['K', m2]['t']) in h.FP: m.Add(h.FP[ix[g2], st['K', m2]['t']][pR] == 0)    # g2 has left R
    if lam:
        for v in others + ghosts:
            x = p3_and_out(v); m.Add(sum(h.E[ix[v], k] for k in h.V if k != ix[v]) + h.UT[ix[v]] == 9).OnlyEnforceIf(x)
    gmoved = {}
    for v in ghosts:                                  # a ghost that changes part is in a full club whenever it is in a 3-part
        gmoved[ix[v]] = m.NewBoolVar(''); m.AddMaxEquality(gmoved[ix[v]], [c for _, _, c in gch[v]])
    for s in h.states:                                                          # full clubs: K3 components while inactive
        for k in s['three']:
            if k >= h.nd: continue
            if k in h.present:
                m.AddBoolOr([gmoved[k].Not(), h.FP[k, s['t']][0].Not(), h.CL[k, s['t']]]); m.AddBoolOr([gmoved[k].Not(), h.FP[k, s['t']][1].Not(), h.CL[k, s['t']]]); continue
            if s['part'].get(k) == '?': m.AddBoolOr([h.FP[k, s['t']][2], h.CL[k, s['t']]])
            else: m.Add(h.CL[k, s['t']] == 1)
    return h

if __name__ == '__main__':
    a = dict(x.split('=') for x in sys.argv[1:]); res = []
    only = [int(x) for x in a['ONLY'].split(',')] if 'ONLY' in a else None
    CLUB = None
    if 'CLUB' in a:      # CLUB=i|ii  IDS=w1:2,s1:1  CHAIN=2|3|d  KBL=w1
        CLUB = dict(var=a['CLUB'], ids={x.split(':')[0]: int(x.split(':')[1]) for x in a['IDS'].split(',')} if a.get('IDS') else {},
                    chain=(int(a['CHAIN']) if a.get('CHAIN', '').isdigit() else a.get('CHAIN')), kb=a.get('KBL'))
    for pat in a.get('PAT', 'I,II,III').split(','):
        L = instances(pat); print(pat, len(L), 'instances', flush=True)
        for idx, I in enumerate(L):
            if only is not None and idx not in only: continue
            t0 = time.time(); h = build(I, extra=int(a.get('EXTRA', 2)), d4=a.get('D4', '1') == '1', rule=a.get('RULE'), link=a.get('LINK', '1') == '1', name=a.get('NAME', ''), ng=int(a.get('NG', 10)), lam=a.get('LAM', '1') == '1', do=a.get('DO', '1') == '1', gf=a.get('GF', '1') == '1', mid=int(a['MID']) if 'MID' in a else None, xb=a.get('XB', '0') == '1', club=CLUB)
            if int(a.get('ROUNDS', 0)) == 0: r = h.solve(float(a.get('TL', 60)))[0]
            else: r = h.run(kmax=2, rounds=int(a['ROUNDS']), tl=float(a.get('TL', 60)), quiet='V' not in a)
            res.append(dict(I, idx=idx, r=r, s=round(time.time() - t0, 1)))
            print(pat, idx, 'j', I['j'], 'a>', I['da'], 'b>', I['db'], 'g', I['g'], 'w', I['w'], 'Sa' if I['Sa'] else '', 'Sb' if I['Sb'] else '', '->', r, f'{time.time()-t0:.1f}s', flush=True)
    from collections import Counter
    print(Counter((x['pat'], x['r']) for x in res))
    if 'OUT' in a: json.dump(res, open(a['OUT'], 'w'), indent=0)
