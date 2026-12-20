import sys, random, time, pickle, collections, os
import harn, truecfg as T
from t1 import opt
t0 = time.time(); best = {}
def small_graph(rnd):
    r = rnd.random()
    if r < 0.4: n = rnd.choice((9, 10)); return T.co_sparse(n, rnd.randint(0, 3) if n == 9 else rnd.randint(2, 4), rnd)
    n, E = rnd.choice([lambda: T.join(T.K(9)), lambda: T.join(T.K(6), T.C(5)), lambda: T.join(T.K(4), T.C(5), T.K(2))])()
    return T.periphery(n, E, rnd.randint(1, 13 - n) if n < 13 else 0, rnd, 0.1, 0.5)
for seed in range(int(sys.argv[1]), int(sys.argv[1]) + 100000):
    if time.time() - t0 > float(sys.argv[2]): break
    rnd = random.Random(seed); n, E = small_graph(rnd); E = sorted(set((min(a, b), max(a, b)) for a, b in E)); adj = T.to_adj(n, E)
    r = opt(adj, n, E, K=300, seed=seed, tl=20)
    if isinstance(r, str): continue
    bst, smin, tot, parts = r
    for unc, part in rnd.sample(parts, min(4, len(parts))):
        for rep in range(3):
            L = harn.make_layout(adj, n, unc, part, rnd, nghost=rnd.choice((0, 1)), npool=rnd.choice((0, 1)))
            tau = harn.assignment(L, part)
            for mrep in range(8):
                w, log = harn.mutate(L, tau, rnd, rnd.choice((1, 1, 2)))
                if w is None or not log: continue
                try: h, vw, cls = harn.clauses_from(L, w, lim=25)
                except AssertionError: continue
                if not cls: continue
                tt = harn.truth(h, tau, cls)
                for j, (lab, v, lits) in enumerate(cls):
                    if tt[j]: continue
                    ins = []; vv = v
                    while vv is not None:
                        ins += vv.get('IN', []); vv = vv.get('rec') or (vv['tie'][1] if vv.get('tie') and vv['tie'][0] == 'rec' else None)
                    ab = [i for i in ins if not tau['used'][i]]
                    mech = ('A_ghost' if ab[0] < L['nd'] else 'A_pool') if ab else ('C' if 'rec' in lab else ('B' if 'OUThid2' in lab else 'other:' + lab))
                    if lab.startswith('vm'): mech += '(vm)'
                    size = (L['M'], len(log), len(lits))
                    if mech not in best or size < best[mech][0]:
                        best[mech] = (size, dict(seed=seed, n=n, E=E, unc=unc, part=part, best=bst, smin=smin, L=L, tau=tau, w=w, log=log, lab=lab, j=j, v={k: x for k, x in v.items() if k != 'vw'}))
                        print(round(time.time() - t0), mech, size, lab, log, flush=True)
pickle.dump(best, open('/tmp/ref7/small.pkl', 'wb'))
