import os
import random, time, subprocess, truecfg as T
def opt(adj, n, E, K=200, seed=0, tl=60):
    inp = f"{n} {len(E)}\n" + "\n".join(f"{a} {b}" for a, b in E) + f"\n{K} {seed}\n"
    try: r = subprocess.run([os.path.join(os.path.dirname(os.path.abspath(__file__)), 'enum')], input=inp, capture_output=True, text=True, timeout=tl).stdout.split('\n')
    except subprocess.TimeoutExpired: return 'TIMEOUT'
    if r[0] in ('COL', 'NONE'): return r[0]
    best, smin, tot = map(int, r[0].split()); parts = []
    for s in r[1:]:
        if not s: continue
        unc = s.index('u'); parts.append((unc, {v: int(c) for v, c in enumerate(s) if c != 'u'}))
    return best, smin, tot, parts
if __name__ == '__main__':
    rnd = random.Random(1)
    for i in range(14):
        n, E = T.gen_graph(rnd); E = sorted(set((min(a,b),max(a,b)) for a,b in E)); adj = T.to_adj(n, E); t0 = time.time()
        r = opt(adj, n, E)
        if isinstance(r, str): print(i, n, r, round(time.time()-t0,2)); continue
        best, smin, tot, parts = r
        for unc, part in parts[:20]: T.verify(adj, n, best, smin, unc, part)
        print(i, n, len(E), 'best', best, 'smin', smin, 'total', tot, 'sample', len(parts), 'maxdeg', max(len(adj[v]) for v in adj), round(time.time()-t0,2), flush=True)
