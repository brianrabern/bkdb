"""Local cuts for an extra selector with one doubled port.

Python 3, standard library. The two enumerations in TRIANGLE_DOUBLE.md
run with no graph order parameter. Use --lean to emit the finite input.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations, product
import sys

from channel_slack import families
from triangle_channels import fits


def endpoints(n, prefix=()):
    """Restricted growth strings for the endpoints of n loopless edges."""
    if len(prefix) == 2*n:
        yield tuple(zip(prefix[::2], prefix[1::2]))
        return
    for v in range(max(prefix, default=-1)+2):
        if len(prefix) % 2 and prefix[-1] == v:
            continue
        yield from endpoints(n, prefix+(v,))


def canon(edges, p, q):
    def number(seq):
        vertices = list(dict.fromkeys(seq))
        return tuple(map(vertices.index, seq))
    return min(number(tuple(i for e, s in zip(a+b, signs) for i in e[::s])+u+v)
               for u, v in ((p,q), (q,p))
               for a in permutations(edges[:2]) for b in permutations(edges[2:])
               for signs in product((1,-1), repeat=len(edges)))


def layouts(n):
    for edges in endpoints(n):
        used = Counter(v for edge in edges for v in edge)
        if max(used.values()) > 4:
            continue
        pool = []
        # At most one end of each client can be outside the edge set.
        for m, t in permutations(range(len(used)+2), 2):
            cross = [len({m,t}.intersection(e)) == 1 for e in edges]
            if all(cross[:2]) and any(cross[2:]) and used[m] <= 2 and used[t] <= 3:
                pool.append((m,t))
        for p, q in combinations_with_replacement(pool, 2):
            if max((used + Counter(p+q+(p[0],q[0]))).values()) <= 4:
                yield canon(edges, p, q)


def cuts(edges, p, q):
    """Use one or both clients and put one full port inside."""
    ports = [set(edges[0]), set(edges[1]), set().union(*edges[2:])]
    result = set()
    for chosen in [(p,), (q,), (p,q)]:
        for port in ports:
            inside = frozenset(port.union(*chosen))
            room = 4*len(inside) - sum(len(inside.intersection(e)) for e in edges)
            if room - 3*len(chosen) <= 5:
                result.add(inside)
    return sorted(result, key=mask)


def mask(vertices):
    return sum(1 << (5*v) for v in vertices)


def reason(sets, slots):
    def spare(r, x):
        return sum(2-slots[v,x] for v in r)
    if any(max(spare(r,0), spare(r,1)) < 3 for r in sets):
        return 'short'
    for x in range(2):
        tight = [r for r in sets if spare(r,x) == 3 and spare(r,1-x) < 3]
        for r, s in combinations(tight, 2):
            if spare(r & s,x) == 2 and spare(r | s,1-x) == 0:
                return 'overlap'
    return 'fan'


def boards(n):
    counts = Counter()
    for seq in sorted(set(layouts(n))):
        edges = list(zip(seq[:-4:2], seq[1:-4:2]))
        p, q = seq[-4:-2], seq[-2:]
        sets = cuts(edges, p, q)
        # The first edge of each client is charged only at the middle.
        rows = edges + [(p[0],), p, (q[0],), q]
        for tail in product(range(2), repeat=len(rows)-1):
            colors = (0,) + tail
            slots = Counter((v,c) for row,c in zip(rows, colors) for v in row)
            if max(slots.values()) > 2:
                continue
            why = reason(sets, slots)
            counts[why] += 1
            if why == 'fan':
                if not (edges[:2] == [(0,1),(0,2)] and p[1] == q[1] == 0 and 3 <= p[0] < q[0]
                        and colors[:2] == (0,0) and colors[-4:] == (0,1,0,1)
                        and all(slots[m,0] == 2 and slots[m,1] == 1 for m in (p[0],q[0]))
                        and all(slots[m,0] == 1 and slots[m,1] == 0 for m in (1,2))
                        and sum(v in e for v in p[:1]+q[:1] for e in edges[2:]) == 2):
                    raise ValueError((edges, p, q, colors))
        yield (list(map(mask, rows)), list(map(mask, sets)))
    print(n, 'active edges:', dict(counts), file=sys.stderr)


def split_shapes():
    # d,w,A,B = 0,1,2,3. Only one spare incidence at A,B together.
    # Put it at A by symmetry. First colors of the two paths are 00 or 01.
    for last, c, b, f in product(range(2), repeat=4):
        for seq in product(range(2,8), repeat=4):
            u, v, r, s = seq
            if min(u,r) < 4 or u == v or r == s or (v < 4 and s < 4) or 3 in seq:
                continue
            if list(dict.fromkeys(i for i in seq if i >= 4)) != list(range(4,max(seq)+1)):
                continue
            if fits(((0,b,u,v), (c,f,r,s))):
                yield [[(0,1,1), (2,3,last)], [(0,u,0), (u,v,b)], [(0,r,c), (r,s,f)]]


def projection(edges, x):
    return [[(l,h) for l,h,y in row if x == y] for row in edges]


def split_clients(edges):
    cap = Counter((i,x) for row in edges for l,h,x in row for i in (l,h))
    for i in range(4):
        cap[i,0] = cap[i,1] = 2
    # A free slot at A can serve the first edge of a client only
    # if the receiving guard also touches A in that color.
    if not any(2 in (l,h) for row in edges[1:] for l,h,_ in row):
        cap[2,edges[0][1][2]] = 1
    pool = []
    for x in (0,1):
        ports = projection(edges, x)
        for m, t in permutations(range(max(i for i,j in cap)+1), 2):
            if all(any((l in (m,t)) != (h in (m,t)) for l,h in port) for port in ports):
                pool.extend((a,2,m,t,x) for a in (2,x))
    yield from families(pool, cap)


def split_cut(edges, clients):
    # Always silent in 1,2. A client spending a first-color slot
    # at A forces mixed singletons, hence silence in 0,2 as well.
    spare = any(m == 2 and a != 2 for a,_,m,t,x in clients)
    for x in ((1,0) if spare else (1,)):
        ports = projection(edges, x)
        paths = [(a,m,t) for a,_,m,t,y in clients if y == x]
        for k in (1,2):
            for chosen in combinations(paths, k):
                for port in ports:
                    inside = {i for _,m,t in chosen for i in (m,t)}
                    inside.update(i for e in port for i in e)
                    used = sum(i in inside for row in ports for e in row for i in e)
                    room = 4*len(inside) - used - 3*k
                    first = 2*len(inside) - used - sum(a == x and m in inside for a,m,t in paths)
                    two = 2*len(inside) - sum((a == 2 and m in inside)+(m in inside)+(t in inside)
                                             for a,m,t in paths)
                    if room <= 5 and max(first,two) < 3:
                        return room, first, two
    raise ValueError((edges, clients))


def exceptional():
    counts = Counter()
    for edges in split_shapes():
        for clients in split_clients(edges):
            counts[len(clients)] += 1
            if edges[0][1][2] == 0 and sum(x == 1 for *_,x in clients) > 2:
                raise ValueError('too many on the silent board')
            if len(clients) >= 4:
                yield split_cut(edges, clients)
    print('Split clients:', sorted(counts.items()), file=sys.stderr)


def check(lean):
    data = []
    for n in (3,4):
        records = list(boards(n))
        print(len(records), 'layouts', file=sys.stderr)
        data.extend(records)
    extra = list(exceptional())
    if lean:
        for name, kind, items in [('boards', 'Layout', data), ('rescues', 'Nat × Nat × Nat', extra)]:
            print(f'def {name} : List ({kind}) := [')
            print(',\n'.join('  '+str(item) for item in items)+']')


if __name__ == '__main__':
    check('--lean' in sys.argv)
