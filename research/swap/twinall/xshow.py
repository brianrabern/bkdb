"""print the twin / extra structure of an xch witness and re-check exchanges with a larger KMAX"""
import sys, json, xch
w = json.load(open(sys.argv[1])); kmax = int(sys.argv[2]) if len(sys.argv) > 2 else 3
L, M, SX = w['L'], w['M'], w['SX']; adj = {i: set() for i in range(M)}
for a, b in w['edges']: adj[a].add(b); adj[b].add(a)
tw = {int(k): v for k, v in w['twins'].items()}; nm = {v: f'x{k}' for k, v in tw.items()}
nm.update({c: f'c{c}' for c in range(L)}); nm.update({s: f's{j}' for j, s in enumerate(SX)})
N = lambda i: nm.get(i, f'u{i}')
print('used', sum(w['used']), '| SX', SX)
for k, x in sorted(tw.items()):
    print(N(x), 'part', w['part'][x], '| P3 nbrs', [N(s) for s in sorted(adj[x]) if w['part'][s] == 2], '| unnamed', w['U'][x],
          '| own part', [N(s) for s in sorted(adj[x]) if w['part'][s] == w['part'][x]], '| other part', [N(s) for s in sorted(adj[x]) if w['part'][s] == 1 - w['part'][x]])
for c in list(range(L)) + SX:
    print(N(c), 'P0', [N(s) for s in sorted(adj[c]) if w['part'][s] == 0], 'P1', [N(s) for s in sorted(adj[c]) if w['part'][s] == 1], 'unnamed', w['U'][c])
v = xch.violations(w, kmax=kmax, limit=5)
print('exchanges with KMAX =', kmax, ':', len(v), [{k: [N(i) for i in e[k]] if isinstance(e[k], list) else e[k] for k in ('y', 'OUT', 'with_y', 'IN')} for e in v[:3]])
