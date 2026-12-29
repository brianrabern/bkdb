"""Independent finite check of the prism construction in proofs/book/HALL_CORE.md.

Run with Python 3. No third-party packages. The proof for all even k >= 4
is in the note. The default instance has 288 vertices.
"""
from collections import defaultdict, deque
from itertools import combinations, product
import sys


def build(k):
    assert k >= 4 and k % 2 == 0
    graph = defaultdict(set)
    columns = list(product(range(k), range(2), range(3)))
    high = {(g, x) for g in columns for x in "abcde"}

    def clique(vertices):
        for v, w in combinations(vertices, 2):
            assert v != w and w not in graph[v]
            graph[v].add(w)
            graph[w].add(v)

    def special(g):
        return (g[0] + g[1]) % 2 == 0

    def across(g):
        i, j, r = g
        return (((i - 1) % k, j, 1), ((i + 1) % k, j, 0), (i, 1 - j, 2))[r]

    pieces = []
    for g in columns:
        i, j, r = g
        if r == 0:
            for x in "abc" if special(g) else "abce":
                clique([((i, j, s), x) for s in range(3)])
        if special(g):
            clique([(g, 'd'), (g, 'e'), (across(g), 'd')])
        for h in "de":
            triangle = [(g, h + x) for x in "abc"]
            pieces.append(triangle)
            clique(triangle)
            for x in "abc":
                for y in [x, h]:
                    clique([(g, h + x), (g, y)])
        for x in "abc":
            clique([(g, 't'), (g, x)])
    for side in [False, True]:
        tips = [(g, 't') for g in columns if special(g) == side]
        assert len(tips) % 2 == 0
        for v, w in zip(tips[::2], tips[1::2]):
            pieces.append([v, w])
            clique([v, w])
    return dict(graph), high, pieces


def five_paths(graph, high):
    # Split lows into in/out vertices. Each cut edge costs one, as does
    # each deleted low. Five paths from one high to every other suffice.
    net = defaultdict(dict)

    def arc(x, y):
        net[x][y] = 1
        net[y].setdefault(x, 0)

    for v in graph:
        if v not in high:
            arc((v, 0), (v, 1))
        for w in graph[v]:
            arc((v, int(v not in high)), (w, 0))
    root = next(iter(high))
    s = (root, 0)
    for v in high - {root}:
        t = (v, 0)
        cap = {x: row.copy() for x, row in net.items()}
        for _ in range(5):
            prev = {s: None}
            queue = deque([s])
            while queue and t not in prev:
                x = queue.popleft()
                for y, c in cap[x].items():
                    if c and y not in prev:
                        prev[y] = x
                        queue.append(y)
            assert t in prev, (root, v)
            y = t
            while y != s:
                x = prev[y]
                cap[x][y] -= 1
                cap[y][x] += 1
                y = x


def check(k):
    graph, high, pieces = build(k)
    low = graph.keys() - high
    assert len(high) == 30*k and len(low) == 42*k
    assert all(len(graph[v]) == 4 + (v in high) for v in graph)
    for v in high:
        x, y = graph[v] & high
        assert y in graph[x]
    assert set().union(*pieces) == low
    for piece in pieces:
        for v in piece:
            assert graph[v] & low == set(piece) - {v}
    rows = [graph[v] & high for v in low]
    assert all(len(r) >= 2 and all(not graph[x] & r for x in r) for r in rows)
    assert all(len(r & s) <= 1 for r, s in combinations(rows, 2))

    # A column with three demands needs two of a,b,c in the common
    # class when d,e are adjacent. Check all choices of the three pairs.
    for x, y, z in product("abc", "abc", combinations("abc", 2)):
        pairs = [set("d"+x), set("e"+y), set(z)]
        for mask in range(8):
            common = set().union(*(r for i, r in enumerate(pairs) if mask >> i & 1))
            rest = [r for i, r in enumerate(pairs) if not (mask >> i & 1)]
            if len(common) + 2*len(rest) == len(set.union(common, *rest)):
                assert set("de") <= common or len(common & set("abc")) >= 2

    # Explicit colouring of the highs with a=b different from c.
    colour = {}
    for g, x in high:
        i, j, r = g
        colour[g, x] = (r + (x == 'c')) % 3
        if x == 'd' and (i+j) % 2:
            colour[g, x] = 3
        if x == 'e' and (i+j) % 2 == 0:
            colour[g, x] = (r+1) % 3
    for piece in pieces:
        for assignment in product(range(4), repeat=len(piece)):
            if len(set(assignment)) == len(piece) and all(
                all(c != colour[w] for w in graph[v] & high) for v, c in zip(piece, assignment)
            ):
                colour.update(zip(piece, assignment))
                break
        else:
            raise AssertionError(piece)
    assert all(colour[v] != colour[w] for v in graph for w in graph[v])
    five_paths(graph, high)
    for x, y in combinations(graph, 2):
        start = next(v for v in graph if v != x and v != y)
        seen = {x, y, start}
        queue = [start]
        for v in queue:
            for w in graph[v] - seen:
                seen.add(w)
                queue.append(w)
        assert len(seen) == len(graph), (x, y)
    print(f"k={k}, {len(high)} highs, {len(low)} lows, {len(pieces)} components. All checks passed.")


if __name__ == "__main__":
    check(int(sys.argv[1]) if len(sys.argv) > 1 else 4)
