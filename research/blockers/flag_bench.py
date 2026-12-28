"""Adversarial cancellation test and seeded checks. Python 3, standard library."""
from collections import Counter
from itertools import chain, combinations
from random import Random
import sys

from flag_tests import certificate, local, multiply
from gadget_cover import Board


def example():
    sizes = (2, 4, 2, 2, 2, 2)
    groups = [tuple(range(4*i, 4*i+s)) for i,s in enumerate(sizes)]
    pieces = [((x,c,d), (4+(i+x)%4,c,d))
              for i,(c,d) in enumerate(groups[2:]) for x in range(2)]
    adj = {x: set() for x in chain.from_iterable(groups)}

    def edge(x,y):
        adj.setdefault(x,set()).add(y)
        adj.setdefault(y,set()).add(x)

    for g in groups:
        for x,y in combinations(g,2):
            edge(x,y)
    color = {x:j for g in groups for j,x in enumerate(g)}
    for i, rows in enumerate(pieces):
        edge(24+2*i, 25+2*i)
        for j, row in enumerate(rows):
            u = 24+2*i+j
            for x in row:
                edge(x,u)
            color[u] = 3 if j == 0 else 2
        if color[rows[1][0]] == 2:
            color[24+2*i], color[25+2*i] = 2,3
    assert len(adj) == 30
    for v in adj:
        assert len(adj[v]) == (5 if v < 24 else 4)
        assert all(color[v] != color[w] for w in adj[v])
        if v not in groups[1]:
            assert len(adj[v].intersection(groups[1])) <= 1
    for pair in combinations(adj,2):
        todo = [next(x for x in adj if x not in pair)]
        seen = set(pair)
        while todo:
            x = todo.pop()
            if x not in seen:
                seen.add(x)
                todo.extend(adj[x]-seen)
        assert len(seen) == len(adj)
    # A helper in isolation has zero linear projection. For all other
    # choices it suffices to check the 63 subsets of the first six highs.
    # Helpers cancel from every row difference, regardless of selection.
    for mask in range(1,64):
        selected = [x for i,x in enumerate(groups[0]+groups[1]) if mask>>i & 1]
        index = {}
        widths = []
        for g in groups[:2]:
            a = [x for x in g if x in selected]
            index.update({x:g[0]+j for j,x in enumerate(a)})
            widths.append(len(a)+4-len(g))
        widths = tuple(widths)
        f = {():1}
        for a,b in pieces:
            if a[0] in index or b[0] in index:
                g = {(index[x],):sign for x,sign in [(a[0],1),(b[0],-1)] if x in index}
                f = multiply(f,g,widths)
        assert not f
    raw = [([(0,1)], p) for p in pieces]
    for g in groups[2:] + [sum(groups[2:], ())]:
        answer = local(sizes,raw,g)
        assert answer
    print('30 vertices, 3-connected, 4-colored. All linear choices fail. '
          'Each helper pair has a quadratic repair.',flush=True)


def sample():
    rng = Random(555)
    for sizes in [(3,3),(4,3,1),(3,3,2),(4,3,3),(4,4,2),(3,2,1),(3,3,3)]:
        b = Board(sizes)
        masks = list(b.pieces())
        best, alternate = len(b.colors), 0
        for rep in range(1200):
            cap, chosen, rest = list(b.budget), [], b.full
            while sum(cap) >= 4:
                poss = []
                for p,mask in rng.choices(masks,k=100):
                    volume = bin(mask & rest).count("1")
                    if volume and all(cap[x]>=n for x,n in Counter(chain.from_iterable(p)).items()):
                        poss.append((volume**(1 if rep%3 else 0)*rng.random(),p,mask))
                if not poss:
                    break
                _,p,mask = max(poss)
                chosen.append(p)
                rest &= ~mask
                for x in chain.from_iterable(p):
                    cap[x] -= 1
            best = min(best,bin(rest).count("1"))
            assert rest
            res = certificate(chosen)
            assert res
            alternate += any(res[0])
            if rep % 50 == 0:
                raw = [([tuple(range(len(p)))] if len(p)>1 else [], p) for p in chosen]
                assert local(sizes,raw,b.ports)
        print(sizes,'min remaining',best,'alternate',alternate,flush=True)


if __name__ == '__main__':
    # Positive control for the cover masks. The two sides of an Ore
    # composition use a two-vertex boundary excluded by Board.pieces().
    small = Board((1,1))
    a = small.blocked(((0,4),)*3)
    b = small.blocked(((0,), (0,), (4,), (4,)))
    assert a and b and not a & b and a | b == small.full
    example()
    if '--sample' in sys.argv:
        sample()
