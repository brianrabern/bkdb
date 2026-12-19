import sys, json, k2x
pat, idx = sys.argv[1], int(sys.argv[2]); I = k2x.instances(pat)[idx]; print(I)
h = k2x.build(I, name=(sys.argv[3] if len(sys.argv) > 3 else ''), ng=int(sys.argv[4]) if len(sys.argv) > 4 else 10); r = h.run(kmax=2, rounds=80, tl=200, quiet=True, out='/tmp/w.json')
if r == 'CLEAN':
    w = json.load(open('/tmp/w.json')); nm = w['names']; nd = len(nm); used = w['used']
    lab = lambda i: nm[i] if i < nd else f'f{i}({w["B"][str(i)]})'
    adj = {i: set() for i in range(w['M'])}
    for a, b in w['edges']: adj[a].add(b); adj[b].add(a)
    for i in range(w['M']):
        if used[i] and (i < nd or True): print(f'{lab(i):7s} deg {len(adj[i]) + sum(v for k, v in w["U"].items() if k.startswith(f"{i},") and k.endswith(",0"))}:', ' '.join(lab(k) for k in sorted(adj[i])))
    for s in w['states']:
        if s['name'][0] != 'K': continue
        t = [x['t'] for x in h.states if x['name'] == s['name']][0]
        print(s['name'], 'unc', nm[s['unc']], '|', ' '.join(f"{nm[int(k)]}:{v if v != '?' else '?' + str(w['F'][f'{k},{t}'])}" for k, v in s['part'].items() if used[int(k)]),
              '| unnamed', {nm[i]: [w['U'][f'{i},{p},{t}'] for p in range(3)] for i in range(nd) if used[i] and sum(w['U'][f'{i},{p},{t}'] for p in range(3))})
