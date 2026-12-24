"""Check the local cuts in TRIANGLE_MONO.md. Standard library only.
Run without options for statistics or with --lean for the Lean input.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations
import sys

from triangle_channels import candidates, fits, shapes
from channel_double import mask, reason


def layouts(n=6, edges=(), degrees=(), ordered=True):
    """Introduce new vertices in order. Sort within and between ports."""
    if n == 0:
        yield edges
        return
    old = len(degrees)
    for i in range(old + 1):
        if i < old and degrees[i] == 2:
            continue
        for j in range(i+1, old+1+(i == old)):
            if j < old and degrees[j] == 2:
                continue
            if len(edges) % 2:
                if (i,j) < edges[-1]:
                    continue
                if ordered and len(edges) > 2 and (edges[-1], (i,j)) < edges[-3:-1]:
                    continue
            d = list(degrees) + [0]*(j+1-old)
            d[i] += 1
            d[j] += 1
            yield from layouts(n-1, edges+((i,j),), tuple(d), ordered)


def canonical(edges):
    """A graph of maximum degree two is a union of paths and cycles.
    Record the word of port names along each component."""
    todo = list(enumerate(edges))
    words = []
    while todo:
        vertices = set(todo[0][1])
        for _ in edges:
            for _, e in todo:
                if vertices.intersection(e):
                    vertices.update(e)
        part = [(i,e) for i,e in todo if vertices.intersection(e)]
        todo = [(i,e) for i,e in todo if not vertices.intersection(e)]
        degree = Counter(v for _,e in part for v in e)
        v = min(degree, key=degree.get)
        cycle = degree[v] == 2
        word = []
        while part:
            k = next(k for k,(_,e) in enumerate(part) if v in e)
            j,e = part.pop(k)
            v = sum(e)-v
            word.append(j//2)
        words.append((cycle, word))

    def rename(cycle, word, perm):
        r = tuple(perm[i] for i in word)
        rotations = range(len(r)) if cycle else [0]
        return cycle, min(w[i:]+w[:i] for w in (r,r[::-1]) for i in rotations)
    return min(tuple(sorted(rename(c,w,p) for c,w in words))
               for p in permutations(range(3)))


def tests(ports, clients, ordinary=False):
    """Color zero blocks. Each client is (first color, middle, tip).
    For an ordinary projection the demand has both zero slots reserved
    by the guard condition, even if only one is actually used."""
    degree = Counter(v for port in ports for edge in port for v in edge)
    used = Counter((v,0) for port in ports for edge in port for v in edge)
    if ordinary:
        used[0,0] = 2
    for a,m,t in clients:
        used.update([(m,a),(m,1),(t,1)])
    if max(used.values()) > 2:
        return 'capacity', None
    stable = set()
    for j in range(1, min(2,len(clients))+1):
        for chosen in combinations(clients,j):
            start = {v for _,m,t in chosen for v in (m,t)}
            for port in ports:
                inside = start.copy()
                for _ in port:
                    for edge in port:
                        if inside.intersection(edge):
                            inside.update(edge)
                room = sum(4-degree[v] for v in inside)-3*j
                if room > 5:
                    continue
                if all(inside.intersection(e) for e in port):
                    stable.add(frozenset(inside))
                    continue
                assert not ordinary
                if any(sum(2-used[v,x] for v in inside) >= 3 for x in (0,1)):
                    continue
                # One edge of the retired port is still outside.
                keep = inside - {m for a,m,t in chosen if a == 1}
                known = sum(1 for p in clients if p not in chosen
                            and keep.intersection(p[1:]))
                unknown = sum(4-used[v,0]-used[v,1] for v in keep)
                if room <= 3 or known + unknown < 3:
                    return 'dormant', None
    if ordinary or sum(map(len, ports)) == 3:
        free = [sum((2-used[v,x])*mask([v]) for v in degree) for x in (0,1)]
        return reason(stable,used), (free[0],free[1],tuple(sorted(map(mask,stable))))
    if any(all(sum(2-used[v,x] for v in s) < 3 for x in (0,1)) for s in stable):
        return 'short', None
    return 'pass', None


def ordinary_checks():
    counts = Counter()
    cuts = set()
    both = set()
    for paths in shapes():
        for p,q in combinations_with_replacement(candidates(paths),2):
            if not fits(paths,(p[:4], q[:4])):
                continue
            if p[-1] != q[-1]:
                both.add(paths)
                continue
            x = p[-1]
            ports = [tuple(e for e,c in (((0,m),a),((m,t),b)) if c == x)
                     for a,b,m,t in paths]
            clients = [(int(a == 2),m,t) for a,_,m,t,_ in (p,q)]
            result, data = tests(ports, clients, ordinary=True)
            assert result in ('short','overlap')
            counts[result] += 1
            cuts.add(data)
    assert both == {((0,1,1,2),(0,1,3,2),(1,0,4,5))}
    print('Ordinary pairs:',dict(counts), 'different boards:',both,file=sys.stderr)
    return sorted(cuts)


def profiles(edges):
    n = len(edges)
    doubles = n-3
    ports = [edges[i:i+2] for i in range(0,2*doubles,2)]
    ports.extend([e] for e in edges[2*doubles:])
    deg = Counter(v for e in edges for v in e)
    pool = [(a,m,t) for m,t in permutations(deg,2) for a in (0,1)
            if deg[m]+1-a <= 2 and
            all(any(len({m,t}.intersection(e)) == 1 for e in port) for port in ports)]

    def grow(ps, available):
        mixed = [(m,t) for a,m,t in ps if not a]
        footprint = sum(1 << m for m,t in mixed)
        bonus = 0
        for tip, count in Counter(t for m,t in mixed).items():
            if count != 2:
                continue
            # Each mixed middle has one incident edge of the blocker.
            far = [sum(e)-m for m,t in mixed if t == tip for e in edges if m in e]
            if all(deg[v] < 2 or not any(v in p[1:] for p in ps) for v in far):
                bonus += 1
        yield len(ps),bonus,footprint
        while available:
            p = available.pop()
            if tests(ports,ps+(p,))[0] in ('pass','fan'):
                yield from grow(ps+(p,),available.copy())
    yield from grow((), pool)


def short_checks():
    for n, bound in [(3,1),(4,2),(5,2)]:
        hist = Counter()
        for edges in layouts(n, ordered=False):
            high = max(a for a,_,_ in profiles(edges))
            hist[high] += 1
            assert high <= bound
        print(n, 'edges, client maxima:', sorted(hist.items()), file=sys.stderr)


def check():
    short_checks()
    seen = set()
    profiles_total = 0
    hist = Counter()
    tables = []
    for edges in layouts():
        key = canonical(edges)
        if key in seen:
            continue
        seen.add(key)
        rows = list(profiles(edges))
        profiles_total += len(rows)
        # A row scoring at most four pairs safely with any other row.
        assert max(a+b for a,b,_ in rows) <= 7
        assert max(a for a,_,_ in rows) <= 6
        high = sorted({(a,b,m) for a,b,m in rows if a+b >= 5})
        if high:
            tables.append(high)
        best = max(a+b+c+d for a,b,m in set(rows) for c,d,n in set(rows) if not m & n)
        assert best <= 11
        assert max(a+c for a,b,m in set(rows) for c,d,n in set(rows) if not m & n) <= 10
        hist[best] += 1
    print(len(seen),'layouts,',profiles_total,'profiles, scores:',sorted(hist.items()),file=sys.stderr)
    return tables


if __name__ == '__main__':
    tests_data = ordinary_checks()
    tables = check()
    if '--lean' in sys.argv:
        print('def cuts : List (Nat × Nat × List Nat) := [')
        print(',\n'.join('  (%d,%d,%s)' % (x,y,list(s)) for x,y,s in tests_data))
        print(']\n\ndef tables : List (List Row) := [')
        print(',\n'.join('  '+str(t) for t in tables))
        print(']')
