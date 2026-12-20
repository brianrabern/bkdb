import pickle, sys, itertools, time
import harn, truecfg as T
best = pickle.load(open('/tmp/ref7/small.pkl', 'rb'))
def cpsat_verify(adj, n, bst, smin):
    m, b, p, s3, sg = T.model(adj, n, allow_unc=False); r1 = T.solve(m, tl=120)[0]
    m, b, p, s3, sg = T.model(adj, n); m.Add(s3 >= bst + 1); r2 = T.solve(m, tl=120)[0]
    m, b, p, s3, sg = T.model(adj, n); m.Add(s3 == bst); m.Add(sg <= smin - 1); r3 = T.solve(m, tl=120)[0]
    return r1, r2, r3
for mech in sys.argv[1:]:
    size, c = best[mech]; L = c['L']; n = c['n']; adj = T.to_adj(n, c['E']); t0 = time.time()
    print('=====', mech, c['lab'], 'seed', c['seed'])
    print('graph n =', n, 'edges', c['E']); print('non-edges', [(a, b) for a, b in itertools.combinations(range(n), 2) if b not in adj[a]])
    print('partition: unc', c['unc'], 'parts', {j: [v for v in c['part'] if c['part'][v] == j] for j in range(3)}, '|S3| best', c['best'], 'sigma min', c['smin'])
    T.verify(adj, n, c['best'], c['smin'], c['unc'], c['part'])
    print('independent CP-SAT check (8-colourable? / |S3| > best? / sigma < smin at best?):', cpsat_verify(adj, n, c['best'], c['smin']), f'{time.time()-t0:.1f}s')
    print('roles (vertex: role, index)', {v: (r, L['ix'].get(v)) for v, r in sorted(L['role'].items())})
    print('layout: nd', L['nd'], 'M', L['M'], 'part', L['part'], 'ghosts', L['ghosts'], 'fixed3', L['fixed3'])
    print('mutations tau -> w:', c['log'])
    for nm, A in (('tau', c['tau']), ('w', c['w'])):
        print(' ', nm, 'used', A['used'], 'F', {k[0]: v for k, v in A['F'].items()}, 'B', A['B']); print('     edges', A['edges']); print('     U>0', {k[:2]: v for k, v in A['U'].items() if v})
    v = dict(c['v'])
    def strip(x): return {k: (strip(y) if isinstance(y, dict) else (('rec', strip(y[1])) if k == 'tie' and y and y[0] == 'rec' else y)) for k, y in x.items() if k != 'vw'}
    print('violation found in w:', strip(v))
    h, vw, cls = harn.clauses_from(L, c['w'], lim=25)
    j = [i for i, (lab, v2, lits) in enumerate(cls) if strip(v2) == strip(v)][0]; lits = cls[j][2]
    st = harn.fixed_solver(h, c['tau']); sw = harn.fixed_solver(h, c['w'])
    print('clause has', len(lits), 'literals; values under w:', [int(sw.BooleanValue(l)) for l in lits], 'under tau:', [int(st.BooleanValue(l)) for l in lits])
    names = {}
    for (i, k), e in h.E.items(): names[e.Index()] = f'E[{i},{k}]'
    for (k, t), fp in h.FP.items():
        for p in range(3): names[fp[p].Index()] = f'FP[{k}][{p}]'
    for (i, k, p, t), x in h._nf.items(): names[x.Index()] = f'nf({i},{k},{p}) = E[{i},{k}] & FP[{k}][{p}]'
    for key, x in h._re.items(): names[x.Index()] = 're' + str(tuple(y for y in key if not isinstance(y, tuple) or len(y) < 6))
    for k, x in h.used.items(): names[x.Index()] = f'used[{k}]'
    for k, x in h.present.items(): names[x.Index()] = f'present[{k}]'
    print('literals:', [('NOT ' if l.Index() < 0 else '') + names.get(l.Index() if l.Index() >= 0 else -l.Index() - 1, 'reified#%d' % (l.Index() if l.Index() >= 0 else -l.Index() - 1)) for l in lits])
