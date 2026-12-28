"""Two local ways to lose a support without switching the high colors.

Each consecutive pair is one port. Indices run from zero.
This tests a single clique, without asserting a global obstruction.
"""
from veto_swap import COLORS, ORDERS, put, supports, veto


def orders(board):
    return {order for order in ORDERS
            if all(c != order[i // 2] for i, c in enumerate(board))}


def main():
    board = (3, 3, 3, 2, 2, 1, 2, 1)
    u, x, y = 0, 2, 5
    assert veto(board, u) == {2} and veto(board, x) == {1}
    assert not veto(board, y) and supports(board) == {4, 6}
    # Changing y in any way, including erasure, releases x.
    for color in (*COLORS, None):
        if color != board[y]:
            assert not veto(put(board, y, color), x)
    for color, expected in ((0, {3, 4, 6}), (2, {3, 6}), (3, {3, 4})):
        new = put(board, y, color)
        common = orders(board) & orders(new)
        assert common and veto(new, u) == {2}
        assert supports(new) == expected
        if color == 2:
            assert new[4] == new[5] == 2
        if color == 3:
            assert {order[3] for order in orders(new)} == {3}
        print("new color", color, "supports", sorted(expected),
              "common permutations", sorted(common))


if __name__ == "__main__":
    main()
