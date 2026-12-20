import random, time, truecfg as T
from t1 import opt
t0 = time.time(); agree = 0; tot = 0; col = 0
for seed in range(5000, 5400):
    if time.time() - t0 > 200: break
    rnd = random.Random(seed); n, E = T.gen_graph(rnd)
    if n > 13: continue
    E = sorted(set((min(a, b), max(a, b)) for a, b in E)); adj = T.to_adj(n, E); r = opt(adj, n, E, K=50, seed=seed)
    m, b, p, s3, sg = T.model(adj, n, allow_unc=False); c = T.solve(m, tl=60)[0] != 'INFEASIBLE'
    if r in ('COL', 'NONE'):
        tot += 1; col += 1
        if r == 'COL': agree += c
        else:
            m, b, p, s3, sg = T.model(adj, n); agree += (not c) and T.solve(m, tl=60)[0] == 'INFEASIBLE'
        continue
    bst, smin, total, parts = r; tot += 1
    m, b, p, s3, sg = T.model(adj, n); m.Add(s3 >= bst + 1); r2 = T.solve(m, tl=60)[0]
    m, b, p, s3, sg = T.model(adj, n); m.Add(s3 == bst); m.Add(sg <= smin - 1); r3 = T.solve(m, tl=60)[0]
    ok = (not c) and r2 == 'INFEASIBLE' and r3 == 'INFEASIBLE'; agree += ok
    if not ok: print('DISAGREE', seed, n, c, r2, r3)
print('graphs', tot, 'of which colourable/none', col, 'agree', agree, round(time.time() - t0))
