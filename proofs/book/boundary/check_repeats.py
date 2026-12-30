"""Two checks for REPEATED_CONTACTS.md. Run with Python 3 and NetworkX."""
from itertools import combinations
import networkx as nx

from check_boundary import rank2


def example(same_end=False):
    g = nx.Graph()
    for i in range(4):
        g.add_edges_from(combinations(range(3*i, 3*i+3), 2))

    def high(i, j):
        return 3*(i % 4) + j

    rows = []
    for k in range(6):
        i = k if k < 4 else 2*(k-4)
        a, b = 12+2*k, 13+2*k
        g.add_edge(a, b)
        p, q = (1, 0) if k < 4 else (0, 1)
        left = [high(i, 0), high(i+1, p), high(i+2, 2)]
        right = [high(i, 1), high(i+1, q), high(i+3, 2)]
        if same_end:
            left[1], right[0] = right[0], left[1]
        g.add_edges_from((a, x) for x in left)
        g.add_edges_from((b, x) for x in right)
        rows.append(sum(1 << x for x in left+right))
        w = {x: int(x in left)-int(x in right) for x in range(12)}
        visible = [x for x in left+right if all(
            w[y] != w[x] for y in g[x] if y < 12)]
        assert len(visible) == (2 if same_end else 6)
        assert len({x//3 for x in left+right}) == 4
    assert all(g.degree(x) == 4+(x < 12) for x in g)
    assert rows[0] ^ rows[1] ^ rows[2] ^ rows[3] == 0
    assert nx.is_connected(g)
    # Independent check of colourability. Pick high triangle colours,
    # then try to extend across each low edge separately.
    from itertools import permutations, product
    colours = set(range(4))
    for palette in product(permutations(colours, 3), repeat=4):
        c = [a for part in palette for a in part]
        for v in range(12, 24, 2):
            f, h = (colours - {c[x] for x in g[u] if x < 12} for u in (v, v+1))
            if not any(a != b for a in f for b in h):
                break
        else:
            print("Same end" if same_end else "Opposite ends", "rank", rank2(rows),
                  "connectivity", nx.node_connectivity(g), "extends", palette)
            return rows
    raise AssertionError("No four-colouring")


if __name__ == "__main__":
    assert example() == example(same_end=True)
