import json, sys
w=json.load(open(sys.argv[1])); names=w['names']; nd=len(names); M=w['M']
nm=lambda i: names[i] if i<nd else f'f{i}'
adj={i:set() for i in range(M)}
for a,b in w['edges']: adj[a].add(b); adj[b].add(a)
B={int(k):v for k,v in w['B'].items()}
print('used', sum(w['used']), '| moments', [s['name'] for s in w['states']])
for i in range(M):
    if not w['used'][i]: continue
    print(nm(i).ljust(4), ('P'+str(B[i]) if i>=nd else '  '), ' '.join(nm(k) for k in sorted(adj[i])).ljust(40), '| unnamed (p0,p1,p3) per moment:', ' '.join(''.join(str(w['U'][f'{i},{p},{t}']) for p in range(3)) for t in range(len(w['states']))))
