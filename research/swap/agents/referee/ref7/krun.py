"""re-run k2x cases with the referee's instrumented copy of hist.py (REF_APPLY=1: fixes applied; 0: counted only)"""
import sys, os, time, json
sys.path.insert(0, '/tmp/ref7/fix3'); import hist                      # patched module takes the name 'hist'
sys.path.insert(1, '/home/claude/bkdb/research/swap/hist'); import k2x
assert k2x.Hist is hist.Hist and hist.__file__.startswith('/tmp/ref7/fix3')
a = dict(x.split('=') for x in sys.argv[1:]); pat = a['PAT']; res = []
L = k2x.instances(pat)
for idx in [int(x) for x in a['ONLY'].split(',')]:
    I = L[idx]; t0 = time.time(); hist.REF.clear()
    h = k2x.build(I, mid=int(a['MID']) if 'MID' in a else None)
    r = h.run(kmax=2, rounds=int(a.get('ROUNDS', 80)), tl=float(a.get('TL', 100)), quiet=True)
    print('APPLY' if hist.REF_APPLY else 'COUNT', pat, idx, '->', r, f'{time.time()-t0:.1f}s', dict(hist.REF), flush=True)
