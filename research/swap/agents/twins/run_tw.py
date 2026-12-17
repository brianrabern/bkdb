"""CEGAR driver for the twin experiments (uses static_tw.py here, the catalogue check of research/static/cegar.py).
usage: python3 run_tw.py OPTS=typeB,l6a,tw,swap2 [M=30] [LEVEL=1] [ROUNDS=40] [TL=100] [OUT=wit.json] [EXTRA=name]"""
import sys, os, json, time, itertools
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H); sys.path.insert(0, os.path.join(H, '..', '..', '..', 'static'))
import cegar, static_tw
a = dict(x.split('=') for x in sys.argv[1:]); opts = tuple(a['OPTS'].split(','))
m, X = static_tw.build(M=int(a.get('M', 30)), L=int(a.get('L', 5)), LEVEL=int(a.get('LEVEL', 1)), opts=opts)
if a.get('EXTRA'):
    import extra; getattr(extra, a['EXTRA'])(m, X)
E = X['E']; ng = 0; t0 = time.time()
for rnd in range(int(a.get('ROUNDS', 40))):
    r, w = static_tw.solve(m, X, tl=float(a.get('TL', 100)), workers=1)
    if not w: print('round', rnd, r, 'nogoods', ng, f'{time.time()-t0:.0f}s', flush=True); break
    bad = cegar.bad_sets(w)
    print('round', rnd, 'SAT reducible/K6', len(bad), 'nogoods', ng, f'{time.time()-t0:.0f}s', flush=True)
    if not bad: json.dump(w, open(a.get('OUT', 'wit.json'), 'w')); print('CLEAN'); break
    es = set(map(tuple, w['edges']))
    for S in bad:
        m.AddBoolOr([E[i, k].Not() if (i, k) in es else E[i, k] for i, k in itertools.combinations(sorted(S), 2)]); ng += 1
