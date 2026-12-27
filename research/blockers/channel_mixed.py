"""The projection tests in TRIANGLE_MIXED.md. Run with --lean to emit masks."""
from collections import Counter
from itertools import combinations, combinations_with_replacement
import sys

from channel_double import mask
from channel_mono import tests
from triangle_channels import shapes, candidates, fits


def residual(data):
    """List nonzero residual capacities for each short test."""
    x, y, masks = data
    for q in masks:
        places = [5*i for i in range(10) if (q >> (5*i)) & 1]
        free = [[(v >> i) & 3 for i in places] for v in (x,y)]
        if max(map(sum,free)) < 3:
            yield tuple(sorted(a+b for a,b in zip(*free) if a+b))


def overlap_covers(data, clients):
    """The joined cut can retire both client guards."""
    a, b, sets = data
    both = mask({v for _,m,t in clients for v in (m,t)})
    def spare(z, r):
        return sum((z >> i) & 3 for i in range(0,50,5) if r & (1 << i))
    for x,y in [(a,b),(b,a)]:
        for r,s in combinations(sets, 2):
            if (spare(x,r) == spare(x,s) == 3 and spare(x,r & s) == 2
                    and spare(y,r | s) == 0 and both & (r | s) == both):
                return True
    return False


def private_slots(ports, clients, data):
    """A private free slot identifies the projection opposite its color.

    Check both possible overlaps, including any alternative pair of tests.
    Used for a disjoint trial leading to the unique star in TRIANGLE_FOURTH.
    """
    projection = Counter(v for port in ports for edge in port for v in edge)
    first = Counter(m for a, m, t in clients if a == 0)
    a,b,sets = data
    def spare(z, r):
        return sum((z >> i) & 3 for i in range(0,50,5) if r & (1 << i))
    found = False
    for x,y in [(a,b),(b,a)]:
        for r,s in combinations(sets, 2):
            if (spare(x,r) == spare(x,s) == 3 and spare(x,r & s) == 2
                    and spare(y,r | s) == 0):
                assert x == b
                found = True
                for v in projection:
                    bit = mask({v})
                    if bit & (r ^ s) and spare(b, bit):
                        assert projection[v] > 0
                        assert v == 0 or projection[v] + first[v] == 2
    assert found


def generate(broad=False):
    rows = {name:set() for name in ['goodCuts','pairs','triples']}
    tally = Counter()
    for strict in ((False,) if broad else (False,True)):
        for paths in shapes(strict):
            for size in ([2,3] if strict or broad else [2]):
                for group in combinations_with_replacement(candidates(paths),size):
                    if not fits(paths,tuple(p[:4] for p in group)):
                        continue
                    x = group[0][-1]
                    if any(p[-1] != x for p in group):
                        if strict:
                            # Any pair coming from different boards forces this shape.
                            assert paths == ((0,1,1,2),(0,1,3,2),(1,0,4,5))
                        continue
                    ports = [tuple(e for e,c in (((0,m),a),((m,t),b)) if c == x)
                             for a,b,m,t in paths]
                    clients = [(int(a == 2),m,t) for a,b,m,t,_ in group]
                    outcome, data = tests(ports, clients, ordinary=True)
                    assert outcome in ('short','overlap')
                    if outcome == 'overlap':
                        assert overlap_covers(data, clients)
                    if not strict and not broad:
                        rows['goodCuts'].add(data)
                        tally['good '+outcome] += 1
                        continue
                    rows['pairs' if size == 2 else 'triples'].add(data)
                    if strict and all(a != b for a,b,m,t in paths):
                        assert any(sum(r) < 3 for r in residual(data))
                    if outcome == 'overlap':
                        assert size == 2
                        private_slots(ports, clients, data)
                        tally['overlap'] += 1
                        continue
                    cap = min(residual(data), key=lambda r:(sum(r),r))
                    if sum(cap) < 3:
                        tally[str(size)+' excluded'] += 1
                    else:
                        assert size == 2
                        assert sum(cap) == 3 or cap == (2,2)
                        if cap == (2,2):
                            assert ports == [((0,1),(1,2)),((0,3),(3,2)),((4,5),)]
                            assert {t for a,m,t in clients} == {4,5}
                        tally[cap] += 1
    print(tally,file=sys.stderr)
    return rows


if __name__ == '__main__':
    data = generate()
    if '--broad' in sys.argv:
        extended = generate(broad=True)
        assert extended['pairs'] == data['goodCuts']
        print('Broad pairs and triples:', len(extended['pairs']), len(extended['triples']),
              file=sys.stderr)
        data = {'moreTriples': extended['triples'] - data['triples']}
    if '--lean' in sys.argv:
        for name, group in data.items():
            print('def '+name+' : List Cut := [')
            print(',\n'.join('  (%d,%d,%s)' % (x,y,list(q)) for x,y,q in sorted(group)))
            print(']')
