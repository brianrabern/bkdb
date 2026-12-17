"""Lazy static closure: solve, walk the witness concretely to depth D (sim.walk), and for every state that violates a
fact or has unnamed members add that state's constraints for that path (fixed pool indices), with naming required.
Also forbids induced d1-AT catalogue graphs and K6 (as cegar.py).  A run that ends CLOSED has produced a local structure
in which every state within D moves of the active cycle is fully named and satisfies F1, F3, F6: a closed model to depth D.
usage: python3 lazy.py [M=36] [D=3] [ROUNDS=30] [TL=300] [K=40] [NOCAT=1] [STATE=file.json] [OUT=closed.json]"""
import sys, os, json, time
import static, sim, cegar

a = dict(x.split('=') for x in sys.argv[1:])
M = int(a.get('M', 36)); D = int(a.get('D', 3)); K = int(a.get('K', 40)); R = (3, 3, 2)
STATE = a.get('STATE'); saved = json.load(open(STATE)) if STATE and os.path.exists(STATE) else dict(paths=[], nogoods=[])
m, X = static.build(M=M, R=R, L=int(a.get('L', 5)), LEVEL=1, opts=('hard', 'l6a') + tuple(a['OPTS'].split(',') if a.get('OPTS') else ()))
E, Bp, d0 = X['E'], X['Bp'], X['d0']; memo = {}

def ensure(path):
    path = tuple(tuple(s) for s in path)
    if path in memo: return memo[path]
    x, fr, q = path[-1]
    if len(path) == 1:
        cond = [X['eqlit'](d0[x, q], R[q])]; moved = {x: (2, q)}
    else:
        memp, condp, movedp = ensure(path[:-1])
        mlit = memp.get(x)
        assert mlit is not None, path
        cond = condp + [mlit, X['eqlit'](X['dS'](movedp, x, q), R[q])]
        moved = dict(movedp); moved[x] = (movedp[x][0] if x in movedp else fr, q)
    mem = X['state'](moved, x, q, cond)
    memo[path] = (mem, cond, moved); return memo[path]

def nogood(pat): m.AddBoolOr([E[i, k].Not() if v else E[i, k] for i, k, v in pat])
for p in saved['paths']: ensure(p)
for pat in saved['nogoods']: nogood(pat)
t0 = time.time()
for rnd in range(int(a.get('ROUNDS', 30))):
    r, w = static.solve(m, X, tl=float(a.get('TL', 300)))
    if not w: print('round', rnd, r, 'states', len(memo), 'nogoods', len(saved['nogoods']), f'{time.time()-t0:.0f}s', flush=True); break
    out, opened, ns = sim.walk(w, D, R)
    paths = sorted({p for _, _, p in out} | set(opened), key=len)
    bad = [] if a.get('NOCAT') else cegar.bad_sets(w)
    print('round', rnd, 'SAT  states/depth', ns, 'violating or open paths', len(paths), 'reducible sets', len(bad),
          '| modelled states', len(memo), 'nogoods', len(saved['nogoods']), f'{time.time()-t0:.0f}s', flush=True)
    if not paths and not bad:
        json.dump(w, open(a.get('OUT', 'closed.json'), 'w')); print('CLOSED to depth', D, '- witness written'); break
    es = set(map(tuple, w['edges']))
    for p in paths[:K]:
        if tuple(p) not in memo: ensure(p); saved['paths'].append(p)
    import itertools
    for S in bad:
        pat = [(i, k, (i, k) in es) for i, k in itertools.combinations(sorted(S), 2)]
        nogood(pat); saved['nogoods'].append(pat)
    if STATE: json.dump(saved, open(STATE, 'w'))
