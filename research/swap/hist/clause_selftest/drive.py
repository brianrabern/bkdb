import sys, random, time, pickle, collections, os
import harn, truecfg as T
hist = harn.hist
from t1 import opt
seed0 = int(sys.argv[1]); nseeds = int(sys.argv[2]); budget = float(sys.argv[3]) if len(sys.argv) > 3 else 240
tag = sys.argv[4] if len(sys.argv) > 4 else 'a'
t0 = time.time(); st = collections.Counter(); kinds = collections.Counter(); bad = collections.Counter(); notexcl = collections.Counter(); cex = []
falserep = []; badabs = collections.Counter()
for seed in range(seed0, seed0 + nseeds):
    if time.time() - t0 > budget: break
    rnd = random.Random(seed); n, E = (T.co_sparse(rnd.choice((9, 10, 10)), rnd.randint(1, 4), rnd) if os.environ.get('GSMALL') else T.gen_graph(rnd)); E = sorted(set((min(a, b), max(a, b)) for a, b in E)); adj = T.to_adj(n, E)
    r = opt(adj, n, E, K=300, seed=seed, tl=20)
    if isinstance(r, str): st[r] += 1; continue
    best, smin, tot, parts = r; st['graphs'] += 1
    for unc, part in rnd.sample(parts, min(4, len(parts))):
        T.verify(adj, n, best, smin, unc, part)
        for rep in range(2):
            L = harn.make_layout(adj, n, unc, part, rnd, nghost=rnd.choice((0, 1, 2)), npool=rnd.choice((0, 1, 2)))
            tau = harn.assignment(L, part); assert tau is not None
            others = [a for a in (harn.assignment(L, p2) for u2, p2 in parts if u2 == unc and p2 != part) if a is not None]
            rnd.shuffle(others); others = others[:int(os.environ.get('NOTH', 3))]; st['layouts'] += 1; st['other true configs'] += len(others)
            h, vw, cls = harn.clauses_from(L, tau)
            if cls: st['REPORT ON TRUE CONFIG'] += 1; falserep.append((seed, n, E, unc, part, L, tau, [c[0] for c in cls]))
            for mrep in range(6):
                w, log = harn.mutate(L, tau, rnd, rnd.choice((1, 1, 2, 2, 3, 4)))
                if w is None or not log: continue
                st['witnesses'] += 1
                try: h, vw, cls = harn.clauses_from(L, w, lim=25, hv=((h, vw) if os.environ.get('REUSE') else None))
                except AssertionError as e: st['ASSERT ' + str(e)[:60]] += 1; continue
                if not cls: continue
                st['witnesses with clauses'] += 1
                tw = harn.truth(h, w, cls); tt = [harn.truth(h, A, cls) for A in [tau] + others]
                for j, (lab, v, lits) in enumerate(cls):
                    kinds[lab] += 1
                    if tw[j]: notexcl[lab] += 1
                    for ai, tv in enumerate(tt):
                        if not tv[j]:
                            A_ = ([tau] + others)[ai]; ins = []; vv = v
                            while vv is not None:
                                ins += vv.get('IN', []); vv = vv.get('rec') or (vv['tie'][1] if vv.get('tie') and vv['tie'][0] == 'rec' else None)
                            absent = any(not A_['used'][i] for i in ins)
                            if absent: badabs[lab] += 1; 
                            else: bad[lab] += 1
                            if absent and badabs[lab] > 3: break
                            if len(cex) < 400: cex.append(dict(seed=seed, n=n, E=E, unc=unc, part=part, L=L, tau=([tau] + others)[ai], which=ai, w=w, log=log, lab=lab, j=j, absent=absent,
                                                               v={k: x for k, x in v.items() if k != 'vw'}))
                            break
    print(seed, round(time.time() - t0), dict(st), 'bad(absent IN)', sum(badabs.values()), 'bad(other)', sum(bad.values()), flush=True)
print('KINDS'); [print('  ', k, v, 'violated by a true config: absent-IN', badabs.get(k, 0), 'other', bad.get(k, 0), '| true on own witness:', notexcl.get(k, 0)) for k, v in sorted(kinds.items())]
pickle.dump(dict(cex=cex, kinds=kinds, bad=bad, badabs=badabs, st=st, falserep=falserep), open(os.path.join(os.environ.get('CLAUSE_OUT', '/tmp'), f'clause_selftest_{tag}_{seed0}.pkl'), 'wb'))
print('SUMMARY graphs', st['graphs'], 'layouts', st['layouts'], 'witnesses', st['witnesses'], 'clauses', sum(kinds.values()), '| falsified by a true configuration:', sum(badabs.values()) + sum(bad.values()), '| reports on true configurations:', len(falserep))
sys.exit(1 if (sum(badabs.values()) + sum(bad.values()) or falserep) else 0)
