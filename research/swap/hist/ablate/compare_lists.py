"""Compare the case list of ../k2x.py (instances) with the list the implementer agent derived on its own
(../../agents/implementer/cases_symmetric.json).  Run from this directory: python3 compare_lists.py
A case of the agent is mapped to (j, exit a, exit b, labels of g1 g2, multiset of labels of the arrivals, a in S,
b in S); k2x.py does not order the arrivals w1, w2."""
import json, collections, os
H = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')
src = open(os.path.join(H, 'k2x.py')).read(); i0 = src.index('def instances'); i1 = src.index('def build')
lines = src[:i0].split('\n'); st = [k for k, l in enumerate(lines) if l.startswith('PAT')][0]
ns = {}; exec("import itertools\n" + '\n'.join(lines[st:]), ns); exec(src[i0:i1], ns)
ag = json.load(open(os.path.join(H, '..', 'agents', 'implementer', 'cases_symmetric.json')))
order = {'own': 0, 'a': 1, 'b': 2, 's': 3}
def norm(c):
    co = {k: v for k, v in c['co']}; L = lambda r: {'S': 's', 'a': 'a', 'b': 'b', None: 'own'}[co.get(r)]
    j = c['j']; g = (L('g1'), L('g2')); w = tuple(L(f'w{i}') for i in range(1, j + 1))
    extra = {k: v for k, v in co.items() if k not in ('g1', 'g2', 'w1', 'w2', 'a', 'b')}
    assert not extra, c
    return j, c['a_to'], c['b_to'], g, w, co.get('a') == 'S', co.get('b') == 'S'
for P in ['I', 'II', 'III']:
    mine = ns['instances'](P); K = set()
    for c in mine:
        g = tuple(sorted(c['g'], key=order.get)) if c['j'] == 1 else c['g']
        K.add((c['j'], c['da'], c['db'], g, tuple(sorted(c['w'], key=order.get)), c['Sa'], c['Sb']))
    miss = []; used = set(); n = 0
    for c in ag:
        if c['pattern'] != P: continue
        n += 1; j, da, db, g, w, Sa, Sb = norm(c)
        key = (j, da, db, tuple(sorted(g, key=order.get)) if j == 1 else g, tuple(sorted(w, key=order.get)), Sa, Sb)
        (used.add(key) if key in K else miss.append(c))
    print(f'{P}: k2x.py {len(mine)} cases | agent {n} cases | agent cases not in k2x.py: {len(miss)} | k2x.py cases with no agent case: {len(K - used)}')
    for c in miss: print('   MISSING', c)
    for k in sorted(K - used, key=str): print('   k2x.py only', k)
