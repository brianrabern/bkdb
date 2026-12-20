import sys, os, time
sys.path.insert(0, '/tmp/ref7/fix3'); import hist
sys.path.insert(1, '/home/claude/bkdb/research/swap/hist'); import k2x, k2x_club
assert k2x.Hist is hist.Hist and hist.__file__.startswith('/tmp/ref7/fix3')
key = sys.argv[1]; sub = int(sys.argv[2]); pat, idx, mid, subs = k2x_club.CASES[key]; I = k2x.instances(pat)[idx]; club = subs[sub]
t0 = time.time(); hist.REF.clear(); h = k2x.build(I, mid=mid, club=club)
r = h.run(kmax=2, rounds=80, tl=150, quiet=True)
print('APPLY' if hist.REF_APPLY else 'COUNT', key, club, '->', r, f'{time.time()-t0:.1f}s', dict(hist.REF), flush=True)
