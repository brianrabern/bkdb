"""k2x.py: exhaustion of a K2 club of P3, club-local, with the three sending K4s named.  No assumption on the
rest of P3: any other vertex may sit in a 3-part or be hidden in P3 (a float of hist.py), so long cycles are allowed.

Z = {a, b}; e1 enters, a leaves, e2 enters, b leaves, e3 enters (the exhausting entry).  e1 comes from part 0.
Two entrants with the same origin part are K4-mates, so the origin parts are 001 (pattern I), 010 (II) or 011 (III);
000 is one club sending three times, excluded by hand (docs/LEMMA9_AUDIT.md).  So one club R (the "repeated" club)
sends two of the entrants, at moments m1 < m2, and another club S sends the third, at moment ms:

    I    R = X in part 0 sends e1, e2 (moments 1, 2);  S in part 1 sends e3
    II   R = X in part 0 sends e1, e3 (moments 1, 3);  S in part 1 sends e2
    III  R = Y in part 1 sends e2, e3 (moments 2, 3);  S in part 0 sends e1

R at m1 = {e, e', g1, g2};  R at m2 = {e', g1, g2, w1} (j = 1 arrival in between) or {e', g1, w1, w2} (j = 2: g2,
unmoved at m1, has left; then m1 is the first activation of R and g1 is its arrival).  j = 3 would be a fourth
activation of R.  S at ms = {e'', s1, s2, s3}.

Hand inputs (all in docs/LEMMA9_AUDIT.md): no 3-part club is active four times; a club that has sent two vertices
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

def build(I, extra=2, d4=True, rule=None, link=True):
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
    names = ['a', 'b', 'e1', 'e2', 'e3'] + others
    h = Hist(names, len(names) + extra); ix = h.ix; m = h.m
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
    for t in (1, 2, 3):
        part = dict(fixed[t])
        for v in others:
            if v in E[t]: part[v] = o[t - 1]
            elif d4 and pat == 'I' and t == 3 and v in R2: part[v] = pR      # R is never active after its second send
            else: part[v] = '?'
        for v in E[t]:
            if v in ('a', 'b'): assert part[v] == o[t - 1], (I, v, t)
        e = ent[t]
        cl = None
        if t in cons:
            cl = m.NewBoolVar(f'consec{t}'); cons[t] = cons[t] + (cl,)
        st['K', t] = h.state(f'K{t}', part=part, unc=e, active=E[t], kind='K4', apart=o[t - 1], comps=[comp[t]], consec=cl)
        st['T', t] = h.state(f'T{t}', part=part, unc=e, active=[e] + comp[t], kind='cyc', cyc=[e] + comp[t], same=f'K{t}')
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
    m.Add(h.d(view(st['T', 1], 'a'), ix['a'], da) == 3)                         # the exits
    m.Add(h.d(view(st['T', 2], 'b'), ix['b'], db) == 3)
    for v in others:                                                            # one move per vertex
        for t in (1, 2, 3):
            if (v, t) in um: h.traj(v, um=U(v, t), at=f'K{t}')
        if not any((v, t) in um for t in (1, 2, 3)): h.traj(v)
    for w in W:                                                                 # an arrival was not in R's part before
        if w in ('a', 'b'): continue
        for t in (1, 2, 3):
            if t <= m1 and (ix[w], st['K', t]['t']) in h.FP: m.Add(h.FP[ix[w], st['K', t]['t']][pR] == 0)
    if j == 2 and (ix[g2], st['K', m2]['t']) in h.FP: m.Add(h.FP[ix[g2], st['K', m2]['t']][pR] == 0)    # g2 has left R
    for s in h.states:                                                          # full clubs: K3 components while inactive
        for k in s['three']:
            if k >= h.nd: continue
            if s['part'].get(k) == '?': m.AddBoolOr([h.FP[k, s['t']][2], h.CL[k, s['t']]])
            else: m.Add(h.CL[k, s['t']] == 1)
    return h

if __name__ == '__main__':
    a = dict(x.split('=') for x in sys.argv[1:]); res = []
    only = [int(x) for x in a['ONLY'].split(',')] if 'ONLY' in a else None
    for pat in a.get('PAT', 'I,II,III').split(','):
        L = instances(pat); print(pat, len(L), 'instances', flush=True)
        for idx, I in enumerate(L):
            if only is not None and idx not in only: continue
            t0 = time.time(); h = build(I, extra=int(a.get('EXTRA', 2)), d4=a.get('D4', '1') == '1', rule=a.get('RULE'), link=a.get('LINK', '1') == '1')
            if int(a.get('ROUNDS', 0)) == 0: r = h.solve(float(a.get('TL', 60)))[0]
            else: r = h.run(kmax=2, rounds=int(a['ROUNDS']), tl=float(a.get('TL', 60)), quiet=True)
            res.append(dict(I, idx=idx, r=r, s=round(time.time() - t0, 1)))
            print(pat, idx, 'j', I['j'], 'a>', I['da'], 'b>', I['db'], 'g', I['g'], 'w', I['w'], 'Sa' if I['Sa'] else '', 'Sb' if I['Sb'] else '', '->', r, f'{time.time()-t0:.1f}s', flush=True)
    from collections import Counter
    print(Counter((x['pat'], x['r']) for x in res))
    if 'OUT' in a: json.dump(res, open(a['OUT'], 'w'), indent=0)
