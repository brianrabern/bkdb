import sys
sys.path.insert(0, '/home/claude/bkdb/research/swap/hist'); import hist, k2x
h = k2x.build(k2x.instances('I')[4]); seen = {}
for st in h.states:
    for vw in h.views(st):
        for q in (0, 1):
            if q == st['apart']: continue                      # vm_moves skips the active part
            for vn in h.D:
                if vn == vw['unc'] or vw['part'].get(vn) not in (q, '?'): continue
                s = h.vm_view(vw, q, vn)['sig']; seen.setdefault(s, []).append((st['name'], st['t'], h.nm(vw['unc']), q, h.nm(vn)))
n = 0
for s, L in seen.items():
    if len({id(h.U[0, 0, t]) for _, t, _, _, _ in L}) > 1:
        n += 1
        if n <= 3: print(L)
print('collisions (active part skipped):', n, '| states:', [(s['name'], s['t'], s['kind'], s['apart']) for s in h.states])
