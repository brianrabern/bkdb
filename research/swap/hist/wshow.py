"""print a witness saved by Hist.run(out=...):  python3 wshow.py file.json"""
import sys, json
def show(path):
    w = json.load(open(path)); nm = w['names']; nd = len(nm); used = w['used']
    lab = lambda i: nm[i] if i < nd else f'f{i}({w["B"][str(i)]})'
    adj = {i: set() for i in range(w['M'])}
    for a, b in w['edges']: adj[a].add(b); adj[b].add(a)
    for i in range(w['M']):
        if used[i]: print(f'{lab(i):7s}', ' '.join(lab(k) for k in sorted(adj[i])))
    seen = set()
    for t, s in enumerate(w['states']):
        key = (json.dumps(s['part'], sort_keys=True), s['unc'])
        if key in seen: continue
        seen.add(key)
        print(s['name'], 'unc', nm[s['unc']], '|', ' '.join(f"{nm[int(k)]}:{v if v != '?' else '?' + str(w['F'][f'{k},{t}'])}" for k, v in s['part'].items() if used[int(k)]),
              '| U', {nm[i]: [w['U'][f'{i},{p},{t}'] for p in range(3)] for i in range(nd) if used[i] and sum(w['U'][f'{i},{p},{t}'] for p in range(3))})
if __name__ == '__main__': show(sys.argv[1])
