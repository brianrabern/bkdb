import sys, itertools
sys.path.insert(0, '/home/claude/bkdb/research/swap/hist'); import hist, k2x, k2x_club
def sigs(h):
    out = {}
    for st in h.states:
        for vw in h.views(st):
            for q in (0, 1):
                for vn in h.D:
                    if vn == vw['unc'] or vw['part'].get(vn) not in (q, '?'): continue
                    s = h.vm_view(vw, q, vn)['sig']; out.setdefault(s, set()).add(st['t'])
    return out
def shared(h):
    # moments that share their U and FP variables (same=) are harmless
    cls = {}
    for st in h.states: cls[st['t']] = id(h.U[0, 0, st['t']])
    bad = 0
    for s, ts in sigs(h).items():
        if len({cls[t] for t in ts}) > 1: bad += 1
    return bad
tot = 0
for pat, idxs in (('I', [4, 5, 8, 18, 32]), ('II', [9, 13, 17, 62]), ('III', [0, 15])):
    L = k2x.instances(pat)
    for idx in idxs:
        h = k2x.build(L[idx]); b = shared(h); tot += b; print(pat, idx, 'states', len(h.states), 'colliding derived signatures across moments with different variables:', b, flush=True)
for key in ('I8', 'II13', 'II62', 'II17', 'II62C', 'II17C'):
    pat, idx, mid, subs = k2x_club.CASES[key]; I = k2x.instances(pat)[idx]
    for club in subs[:3]:
        h = k2x.build(I, mid=mid, club=club); b = shared(h); tot += b; print(key, club, 'states', len(h.states), 'colliding:', b, flush=True)
print('TOTAL', tot)
