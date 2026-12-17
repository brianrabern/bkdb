"""Independent concrete check of a static.py witness: walk every move from the base state to depth D and test the
facts F1/F3 (and F6) in each reached state whose new active component is fully named.
usage: python3 sim.py wit.json [D=4] [R=3,3,2]   -> prints violations with the move path that reaches them."""
import json, sys, collections

def walk(w, D=4, R=(3, 3, 2)):
    M = len(w['part']); L = w['L']; U = w['U']
    adj = {i: set() for i in range(M)}
    for i, k in w['edges']: adj[i].add(k); adj[k].add(i)
    used = [i for i in range(M) if adj[i]]
    def deg(part, i, p): return sum(1 for k in adj[i] if part[k] == p) + U[i][p]
    def check(part, x, q, path, out):
        """x just moved into q. returns the named members if the component is fully named, else None."""
        if U[x][q] > 0: return None
        mem = [k for k in adj[x] if part[k] == q]
        def bad(msg): out.append((len(path), msg, path))
        for k in mem + [x]:
            for p in range(3):
                if p != q and deg(part, k, p) < R[p]: bad(f'F3: member {k} has {deg(part,k,p)} < r in P{p+1}')
            if deg(part, k, q) != R[q]: bad(f'F1: member {k} has degree {deg(part,k,q)} != {R[q]} in the active part')
        if R[q] >= 3:
            for k in mem:
                for k2 in mem:
                    if k < k2 and k2 not in adj[k]: bad(f'F1: members {k},{k2} not adjacent')
        for y in used:                               # F6 with v = x
            if y == x: continue
            ay = part[y]; own = deg(part, y, ay) - (1 if ay == q and x in adj[y] else 0)
            for b in range(3):
                if b == ay: continue
                db = deg(part, y, b) - (1 if b == q and x in adj[y] else 0)
                if db < R[b] and db < own: bad(f'F6: {y} (P{ay+1}) has {db} in P{b+1} < own {own}')
        return mem
    out = []; opened = []; seen = set(); nstates = collections.Counter()
    frontier = [(list(w['part']), list(range(L)), ())]
    for depth in range(1, D + 1):
        nxt = []
        for part, act, path in frontier:
            for x in act:
                for q in range(3):
                    if q == part[x] or deg(part, x, q) != R[q]: continue
                    p2 = list(part); p2[x] = q; key = (tuple(p2), x)
                    if key in seen: continue
                    seen.add(key); pth = path + ((x, part[x], q),)
                    mem = check(p2, x, q, pth, out)
                    if mem is None: opened.append(pth); continue
                    nstates[depth] += 1; nxt.append((p2, mem, pth))
        frontier = nxt
    return out, opened, dict(nstates)

if __name__ == '__main__':
    a = dict(x.split('=') for x in sys.argv[2:])
    out, opened, ns = walk(json.load(open(sys.argv[1])), int(a.get('D', 4)), tuple(int(x) for x in a.get('R', '3,3,2').split(',')))
    print('fully named states per depth:', ns, ' states with unnamed members:', len(opened))
    print('violations:', len(out))
    for d, msg, path in sorted(out)[:12]: print(' depth', d, msg, ' path (vertex, from, to; parts 0-based)', path)
