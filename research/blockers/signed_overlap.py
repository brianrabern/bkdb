"""A 23-vertex example separating three sufficient tests from colorability.

Run with Python 3, without -O. No third-party dependencies.
See docs/SIGNED_CONTACTS.md for the proofs and notation.
"""
from collections import Counter
from itertools import combinations, product

TRIANGLES = tuple(tuple(range(i, i + 3)) for i in range(0, 12, 3))
PAIRS = (
    ((0, 3, 6), (0, 3, 6)),
    ((1, 4, 9), (1, 4, 9)),
    ((2, 7, 10), (2, 7, 10)),
    ((3, 8, 11), (5, 7, 11)),
)
SINGLES = ((0, 4, 6, 9), (1, 5, 8, 10), (2, 5, 8, 11))


def main():
    contacts = [end for pair in PAIRS for end in pair] + list(SINGLES)
    edges = [e for q in TRIANGLES for e in combinations(q, 2)]
    edges += [(h, x) for x, ends in enumerate(contacts, 12) for h in ends]
    edges += [(x, x + 1) for x in range(12, 20, 2)]
    assert len(set(edges)) == len(edges) and all(x < y for x, y in edges)
    assert Counter(v for edge in edges for v in edge) == {
        v: 5 if v < 12 else 4 for v in range(23)
    }
    assert all(len(set(q).intersection(row)) <= 1 for row in contacts for q in TRIANGLES)

    # First three low edges have zero signed load at every high.
    assert all(Counter(a) == Counter(b) for a, b in PAIRS[:3])

    # A low edge is tiled. It survives if neither end, or each end
    # exactly once, sees the fourth color. Check all high choices.
    for choices in product(*[(None,) + q for q in TRIANGLES]):
        marked = set(choices) - {None}
        counts = [tuple(len(marked.intersection(row)) for row in pair) for pair in PAIRS]
        assert any(p in ((0, 0), (1, 1)) for p in counts)

    # Every choice fails the one-use test but passes the spacing test.
    for roots in product(*PAIRS):
        uses = Counter(h for row in roots for h in row)
        shared = [h for h in uses if uses[h] > 1]
        assert len(shared) == 1 and uses[shared[0]] == 2
        # The auxiliary graph is diamond-free by single contact.
        # Its only vertex above degree three is this shared high.
        assert shared[0] in (3, 7)

    # Give the first end a missing color and the other end color 3.
    color = [v % 3 for v in range(12)]
    for a, _ in PAIRS:
        color.extend((min({0, 1, 2} - {color[h] for h in a}), 3))
    color.extend([3] * len(SINGLES))
    assert all(color[x] != color[y] for x, y in edges)
    print(f"{len(color)} vertices, {len(edges)} edges. Three basic tests fail. Spacing succeeds.")
    print("Verified coloring:", *color)


if __name__ == "__main__":
    main()
