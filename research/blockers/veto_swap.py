"""Check the two local boards of docs/VETO_BRANCH.md directly.

Each pair of consecutive entries is one port. Row x is entry zero.
The same row y is entry three at Q and entry one at R.
This checks a local exchange, with no global trapping hypothesis.
"""
from itertools import permutations

COLORS = range(4)
ORDERS = tuple(permutations(COLORS))


def put(board, i, value):
    return board[:i] + (value,) + board[i + 1:]


def live(board):
    return any(all(value != order[i // 2] for i, value in enumerate(board))
               for order in ORDERS)


def wall(board):
    return any(all(value == color for i, value in enumerate(board)
                   if i // 2 != omitted)
               for omitted in COLORS for color in COLORS)


def veto(board, i):
    def allowed(new):
        return live(new) and (not wall(new) or wall(board))
    return {c for c in COLORS if not allowed(put(board, i, c))}


def supports(board):
    assert live(board) and not wall(board) and veto(board, 0)
    return {i for i in range(1, 8)
            if board[i] is not None and not veto(board, i)
            and all(not veto(put(board, i, c), 0)
                    for c in (*COLORS, None) if c != board[i])}


def main():
    q = (3, 3, 3, 2, 2, 1, 2, 1)
    r = (3, 2, 3, 3, 2, 1, 2, 1)
    for name, board, banned, ends in (
        ("Q before", q, 2, {4, 6}),
        ("Q after", put(q, 3, 1), 1, {5, 7}),
        ("R before", r, 1, {4, 5, 6, 7}),
        ("R after", put(r, 1, 1), 2, {4, 5, 6, 7}),
    ):
        assert veto(board, 0) == {banned}
        assert supports(board) == ends
        print(name, "veto", banned, "supports", sorted(ends))


if __name__ == "__main__":
    main()
