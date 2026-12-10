"""Stuck K4 under the relaxed move rule.

X is a club in P1, not initially active, with originals a, b, c (a K3). Activation i is created by the arrival w_i
and sends away one original: a, then b, then c. A fourth arrival w4 makes K4 = {w1, w2, w3, w4} active with no
never-moved vertex. Each send goes into P2 (a K3 club) or into P3 (the two ends of a path component; a K2 club is
the special case of adjacent ends). Each arrival comes from an active K4 in P2 ('K') or an active odd cycle in P3
('T'). Everything between listed events is a gap in which X's members do not move.
Goal: every instance UNSAT  =>  no stuck K4 of this kind  (the residual of (*): at most one P2-send).
"""
import itertools, sys, json, time, os
from eng import Model

def build(dests, feeds, init=False):
    roles = []; states = []; trans = []; distinct = []
    def new(*names):
        for nm in names:
            assert nm not in roles, nm
            roles.append(nm)
        return list(names)
    def K4state(mem, part, known=(), **kw):
        st = dict(active=[(r, part, ('K',)) for r in mem], known=[(list(mem), part)] + list(known), l6=True); st.update(kw)
        states.append(st)
    origs = new('a', 'b', 'c'); X = list(origs)
    for i in range(4):
        w = new(f'w{i+1}')[0]
        if states: trans.append(('gap', list(X)))
        if feeds[i] == 'K':
            B = [w] + new(f'{w}_b0', f'{w}_b1', f'{w}_b2')
            K4state(B, 2, known=[(list(X), 1)]); trans.append(('move', w, 2, 1, list(X))); rest = [(B[1:], 2)]
        else:
            states.append(dict(active=[(w, 3, ('C', None))], known=[(list(X), 1)])); trans.append(('move', w, 3, 1, list(X))); rest = []
        A = [w] + X
        # an original already sent into P2 sits in a full club there; while X is active that club is a K3 component
        for j in range(i):
            if dests[j] == '2':
                v0 = origs[j]; rest = rest + [([v0] + new(f'{v0}_y{i}a', f'{v0}_y{i}b'), 2)]
        if i == 3:
            K4state(A, 1, known=rest, no_l9=True)        # the stuck K4: all four are arrivals
            break
        v = origs[i]; X = [r for r in A if r != v]
        if dests[i] == '2':
            F = new(f'{v}_f0', f'{v}_f1', f'{v}_f2')
            K4state(A, 1, known=rest + [(F, 2)]); trans.append(('move', v, 1, 2, F))
            K4state([v] + F, 2, known=[(list(X), 1)])
        else:
            Eo = new(f'{v}_e0', f'{v}_e1'); distinct.append(tuple(Eo))
            K4state(A, 1, known=rest, s3f=list(A)); trans.append(('move', v, 1, 3, Eo))
            states.append(dict(active=[(v, 3, ('C', Eo)), (Eo[0], 3, ('C', None)), (Eo[1], 3, ('C', None))], known=[(list(X), 1)]))
    return dict(roles=roles, states=states, trans=trans, distinct=distinct, unmoved=list(origs))

def run(dests, feeds, tl=300, flags=None, workers=1):
    fl = dict(relaxed=True)
    if flags: fl.update(flags)
    return Model(flags=fl, **build(dests, feeds)).solve(tl, workers)

RESIDUAL = ['333', '233', '323', '332']
CONTROL = ['222', '223', '232', '322']     # two P2-sends: Cranston-Rabern Lemma 9 territory
def instances(pats):
    for d in pats:
        for f in itertools.product('KT', repeat=4): yield (d, ''.join(f))

if __name__ == '__main__':
    pats = RESIDUAL if len(sys.argv) < 3 else sys.argv[2].split(',')
    allx = list(instances(pats)); si, sk = map(int, (sys.argv[1] if len(sys.argv) > 1 else '0/1').split('/'))
    TL = int(os.environ.get('TL', '900')); log = f'x4_{si}.log'
    done = set(l.split()[0] for l in open(log) if l[0] != '#' and l.split()[1] == 'UNSAT') if os.path.exists(log) else set()
    if os.environ.get('KEEPSAT'): done |= set(l.split()[0] for l in open(log) if l[0] != '#') if os.path.exists(log) else set()
    out = open(log, 'a')
    for k, (d, f) in enumerate(allx):
        if k % sk != si or f'{d}/{f}' in done: continue
        t0 = time.time(); r, w = run(d, f, tl=TL)
        out.write(f'{d}/{f} {r} {time.time()-t0:.0f}s\n'); out.flush()
        if w: json.dump(dict(inst=(d, f), wit=w), open(f'x4sat_{d}_{f}.json', 'w'))
    out.write(f'# shard {si}/{sk} done\n'); out.close()
