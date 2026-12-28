"""Independent local check for docs/FORK.md. No solver or Hall test."""
from collections import Counter
from itertools import combinations_with_replacement, permutations, product

COLORS = range(4)
PORTS = [p for n in range(3) for p in combinations_with_replacement(COLORS, n)]
PERMS = list(permutations(COLORS))


def repairs(board):
    """For each clique permutation record exactly the rows that conflict."""
    rows = [(i, c) for i, port in enumerate(board) for c in port]
    witnesses = {}
    for pi in PERMS:
        hit = frozenset(v for v, (i, c) in enumerate(rows) if pi[i] == c)
        if not hit:
            return rows, {}
        witnesses.setdefault(hit, pi)
    return rows, {s: pi for s, pi in witnesses.items()
                  if not any(t < s for t in witnesses)}


def check():
    failed = stuck = 0
    sizes = Counter()
    for board in product(PORTS, repeat=4):
        rows, packets = repairs(board)
        if not packets:
            continue
        failed += 1
        singles = [next(iter(s)) for s in packets if len(s) == 1]
        for x in singles:
            i, c = rows[x]
            forced = all(board[j] == (c, c) for j in COLORS if j != i)
            assert (len(singles) == 1) == forced
            stuck += int(forced)
        for s, pi in packets.items():
            sizes[len(s)] += 1
            assert 1 <= len(s) <= 3
            if len(s) == 1:
                continue
            used = {rows[v][0] for v in s}
            assert set.intersection(*map(set, board))
            if len(used) == 1:
                i, = used
                assert board[i] == (pi[i], pi[i])
            else:
                i, j = used
                pair = {pi[i], pi[j]}
                assert all(set(board[k]) == pair for k in COLORS if k not in used)
                assert pi[i] in board[j] or pi[j] in board[i]
            if len(s) == 3:
                assert sum(map(len, board)) == 8

    # Row 1 is the original blank. Only rows 4, 6, 7 may now move.
    _, packets = repairs(((0, 1), (0, 1), (0, 1), (1, 1)))
    assert frozenset({1}) in packets and frozenset({4, 6, 7}) in packets
    print(f"{len(PORTS)**4} boards, {failed} failed, {stuck} unique single exits")
    print("Minimal sets by size", dict(sorted(sizes.items())))


if __name__ == "__main__":
    check()
