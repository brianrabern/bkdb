import pickle, sys, collections
d = pickle.load(open(sys.argv[1], 'rb')); print(d['st']); print('false reports on true configs:', len(d['falserep']))
want = sys.argv[2] if len(sys.argv) > 2 else None; shown = 0
for c in d['cex']:
    if want and want not in c['lab']: continue
    L = c['L']; print('---', c['lab'], 'seed', c['seed'], 'n', c['n'], 'which true config', c['which'], 'mutations', c['log'])
    print('   roles', {v: (r, L['ix'].get(v)) for v, r in sorted(L['role'].items())}); print('   layout part', L['part'], 'ghosts', L['ghosts'], 'gslots', L['gslots'], 'pool slots', L['pslots'], 'nd', L['nd'], 'M', L['M'])
    print('   violation', c['v'])
    print('   w used', c['w']['used'], 'F', c['w']['F'], 'B', c['w']['B']); print('   tau used', c['tau']['used'], 'F', c['tau']['F'], 'B', c['tau']['B'])
    shown += 1
    if shown >= int(sys.argv[3]) if len(sys.argv) > 3 else 3: break
