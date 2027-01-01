"""A three-position side model. Run with Python 3, no dependencies.

The proposed supports satisfy cut and degree tests but are colourable.
There is no assertion that the exchanges are BK moves.
"""
from itertools import combinations, product

I = range(3)
LIVE = {f"x{i}" for i in I}
ROW = {"m", "n"}
PORTS = {f"p{r}{i}" for r, i in product(I, I)}
HUBS = {f"g{r}{k}" for r, k in product(I, range(4))}
COMMON = {f"c{r}{j}" for r, j in product(I, range(7))}
BLOCK = [{f"z{i}{r}" for r in I} for i in I]
FIXED = COMMON.union(*BLOCK)
REST = ROW | PORTS | HUBS


def host():
    adj = {x: set() for x in FIXED | REST | LIVE}

    def edge(x, y):
        assert x != y and y not in adj[x]
        adj[x].add(y)
        adj[y].add(x)

    def clique(vertices):
        for x, y in combinations(vertices, 2):
            edge(x, y)

    clique(ROW | LIVE)
    for r in I:
        clique(BLOCK[r])
        clique([f"p{r}{a}" for a in I])
        for x in ROW:
            edge(x, f"c{r}6")
        for a in I:
            edge(f"p{r}{a}", f"z{a}{r}")
            for j in [2 * a, 2 * a + 1]:
                edge(f"p{r}{a}", f"c{r}{j}")
            edge(f"x{a}", f"z{a}{r}")
        for k, omit in enumerate([(0, 1), (2, 3), (4, 6), (5, 6)]):
            for j in range(7):
                if j not in omit:
                    edge(f"g{r}{k}", f"c{(r+j)%3}{j}")
    return adj


def five_paths(adj, source, target):
    """Five unit augmentations from a pair to a disjoint pair."""
    residual = {x: dict.fromkeys(sorted(ys), 1) for x, ys in adj.items()}
    for _ in range(5):
        prev = dict.fromkeys(source)
        queue = list(source)
        for x in queue:
            if x in target:
                break
            for y, capacity in residual[x].items():
                if capacity and y not in prev:
                    prev[y] = x
                    queue.append(y)
        else:
            return False
        while prev[x] is not None:
            y = prev[x]
            residual[y][x] -= 1
            residual[x][y] += 1
            x = y
    return True


def check_cuts(adj):
    edges = [(x, y) for x in adj for y in adj[x] if x < y]
    for a, b in combinations(edges, 2):
        if set(a).isdisjoint(b):
            assert five_paths(adj, a, b), (a, b)


def check(G, i):
    x = f"x{i}"
    absent = LIVE - {x}
    adj = {v: G[v] - absent for v in G if v not in absent}
    releases = REST | {x}
    assert {len(adj[v]) for v in releases} == {5}
    assert {v for v in FIXED if len(adj[v]) == 3} == FIXED - COMMON - BLOCK[i]
    assert {len(adj[v]) for v in COMMON | BLOCK[i]} == {4}
    for v in releases:
        assert all(b in adj[a] for a, b in combinations(adj[v] & releases, 2))
        assert len(adj[v] & releases) <= 2

    # Colour all vertices, including the two inactive triangles.
    colour = {"m": 1, "n": 2, x: 3}
    colour.update(dict.fromkeys(COMMON, 0))
    colour.update(dict.fromkeys(HUBS, 1))
    for r, a in product(I, I):
        colour[f"p{r}{a}"] = 1 + (r + a) % 3
        colour[f"z{a}{r}"] = (r + a) % 3
    assert set(colour) == set(adj)
    assert all(0 <= colour[v] < 4 and all(colour[v] != colour[u] for u in adj[v])
               for v in adj)

    def shadow(a):
        return releases | COMMON | BLOCK[a]

    for a in I:
        exits = sum(len(adj[v] - shadow(a)) for v in releases)
        assert exits == 6 + (0 if i == a else 3)
        for b in I:
            if a == b:
                continue
            union = shadow(a) | shadow(b)
            union_exits = sum(len(adj[v] - union) for v in releases)
            assert union_exits == (3 if i in {a, b} else 6)
            assert union_exits + 8 <= (6 if i == a else 12) + (6 if i == b else 12)

    W = shadow(i)
    # Common neighbours for the colour argument.
    assert adj[x] - BLOCK[i] == ROW
    for r in I:
        assert adj[f"z{i}{r}"] == (BLOCK[i] - {f"z{i}{r}"}) | {x, f"p{r}{i}"}
    graph_W = {v: adj[v] & W for v in W}
    high = {v for v in W if len(graph_W[v]) == 5}
    low = W - high
    assert {len(graph_W[v]) for v in low} == {4}
    assert high == ROW | {x} | HUBS | {f"p{r}{i}" for r in I}
    # The only low cycle is the private triangle.
    forest = low - BLOCK[i]
    assert all((adj[v] & low) <= BLOCK[i] for v in BLOCK[i])
    while forest:
        leaves = {v for v in forest if len(adj[v] & forest) <= 1}
        assert leaves
        forest -= leaves
    # If both shores span an edge, choose one edge in each.
    # An independent shore of size at least two has cut size at least eight.
    check_cuts(graph_W)
    print(f"{i}: side {len(adj)}, support {len(W)}, high {len(high)}, low {len(low)}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are checked")
    G = host()
    for i in I:
        check(G, i)
