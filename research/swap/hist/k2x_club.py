"""k2x_club.py: the four cases of K2X.md section 8 in which a and b join the same club C, with C's K4s as listed
partitions (k2x.build(club=...)).  Each case splits by what happens to C between the two arrivals (variant i: nothing,
variant ii: one more arrival) and by which listed roles are original members of C.  Which roles can be: a role in
C's part at the first moment, adjacent to a, that later leaves C; the timing rules out the rest (see K2X.md section 9).
Run: python3 k2x_club.py [ONLY=I8,II13,...] [SUB=0,2] [ROUNDS=80] [TL=150]"""
import sys, time, json, k2x
CASES = {
 'I8':   ('I', 8, None, [dict(var='i'), dict(var='i', ids={'w1': 1}, chain=2), dict(var='ii'), dict(var='ii', ids={'w1': 2}, chain=2)]),
 'II13': ('II', 13, None, [dict(var='i'), dict(var='i', ids={'w1': 2}, chain=3, kb='w1'), dict(var='ii'), dict(var='ii', ids={'w1': 3}, chain=3),
                           dict(var='i', ids={'w1': 2})]),            # w1 leaves C at b's arrival or at a third activation of C
 'II62': ('II', 62, 2, [dict(var='i'), dict(var='i', ids={'w1': 2}, chain='d', kb='w1'), dict(var='i', ids={'w2': 2}),
                         dict(var='i', ids={'w1': 2, 'w2': 3}, chain='d', kb='w1'),
                         dict(var='ii'), dict(var='ii', ids={'w1': 3}, chain='d'), dict(var='ii', ids={'w2': 3}),
                         dict(var='i', ids={'w1': 2}), dict(var='i', ids={'w1': 2, 'w2': 3})]),      # the same without fixing when they leave C
 'II17': ('II', 17, 2, [dict(var='i'), dict(var='i', ids={'s1': 1}), dict(var='ii'), dict(var='ii', ids={'s1': 1}), dict(var='ii', ids={'s1': 2}),
                         dict(var='ii', ids={'s1': 1, 's2': 2})]),
 # section 9(c): the survivors "variant i, no listed role in C", split by where c1 goes: into P3, or by S3F to a club D
 # of the other 3-part whose K4 {c1, q1, q2, q3} is then a listed partition; and by the listed roles among q1, q2, q3
 'I8D':   ('I', 8, None, [dict(var='i', c1p3=True), dict(var='i', kd=True)] + [dict(var='i', kd=True, qids=x) for x in
                          ({'s1': 1}, {'s1': 2}, {'s1': 1, 's2': 2}, {'s1': 2, 's2': 3}, {'s1': 1, 's2': 2, 's3': 3})]),
 'II17D': ('II', 17, 2, [dict(var='i', c1p3=True), dict(var='i', kd=True)] + [dict(var='i', kd=True, qids=x) for x in
                          ({'w1': 2}, {'w2': 2}, {'w1': 2, 'w2': 3})]),
 # section 9(j): the same survivors split by whether C is active a third time before the third entry
 'I8C':   ('I', 8, None, [dict(var='i', noc3=True), dict(var='i', kc='pre')]),
 'II13C': ('II', 13, None, [dict(var='i', noc3=True), dict(var='i', kc='pre')]),
 'II62C': ('II', 62, 2, [dict(var='i', noc3=True), dict(var='i', kc='pre'), dict(var='i', kc='post'), dict(var='i', kc='post', xid='g2')]),   # g2 leaves R after the second entry and may be the arrival at C
 'II17C': ('II', 17, 2, [dict(var='i', noc3=True), dict(var='i', kc='pre'), dict(var='i', kc='post'),
                          dict(var='i', kc='pre', xid='s1'), dict(var='i', kc='post', xid='s1')]),
}
if __name__ == '__main__':
    a = dict(x.split('=') for x in sys.argv[1:]); res = []
    for key in a.get('ONLY', 'I8,II13,II62,II17').split(','):
        pat, idx, mid, subs = CASES[key]; I = k2x.instances(pat)[idx]
        if 'SUB' in a: subs = [subs[int(i)] for i in a['SUB'].split(',')]
        for club in subs[int(a.get('FROM', 0)):]:
            t0 = time.time(); h = k2x.build(I, mid=mid, club=club)
            tag = key + '_' + club['var'] + ''.join('_' + r_ + str(i_) for r_, i_ in club.get('ids', {}).items()) + ('_p3' if club.get('c1p3') else '') + ('_noc3' if club.get('noc3') else '') + ('_kc' + club['kc'] + club.get('xid', '') if club.get('kc') else '') + ''.join('_' + r_ + 'q' + str(i_) for r_, i_ in club.get('qids', {}).items())
            r = h.run(kmax=2, rounds=int(a.get('ROUNDS', 80)), tl=float(a.get('TL', 150)), quiet=True, out=f'/tmp/w_{tag}.json')
            res.append(dict(case=key, club=club, r=r, s=round(time.time() - t0, 1)))
            print(key, 'mid', mid, club, '->', r, f'{time.time()-t0:.1f}s', flush=True)
    if 'OUT' in a: json.dump(res, open(a['OUT'], 'w'), indent=0)
