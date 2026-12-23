"""Historical search using clique sizes alone.

The all-gap proof in docs/BK_CONSEQUENCES.md also uses availability.
Its Lean verification is independent of this finite search.

Each row tests a finite collection of necessary inequalities, not graph instances.
Run with Python 3.10+ from the repository root. No external dependencies.
"""

from fractions import Fraction
from functools import cache


def worst_case(g: int, degree: int, refine=True):
    c = 2 * g + 1
    low = degree - 2 * g
    d = low - 2 * c
    assert g >= 1 and d >= 1
    rates = [Fraction(2 * (g - j), (low + j) * (c - j)) for j in range(g + 1)]

    @cache
    def minimum(parts, budget, need):
        """Minimize sum x_i rate(j_i), with sum x_i <= budget and sum (x_i-j_i) >= need.

        None denotes infeasibility. A witness records (extra clique size, contacts).
        An unused position can take j=x=0.
        """
        if budget < 0 or need > min(budget, parts * c):
            return None
        if need <= 0:
            return Fraction(0), ((0, 0),) * parts
        best = None
        for j, rate in enumerate(rates):
            for x in range(min(c, budget) + 1):
                tail = minimum(parts - 1, budget - x, need + j - x)
                if tail is not None:
                    cost, choices = tail
                    trial = cost + x * rate, ((j, x),) + choices
                    if best is None or trial < best:
                        best = trial
        return best

    @cache
    def obstruction(budget, other):
        # Only the contacts of z are charged. The other endpoint supplies at most "other".
        best = None
        for s in range(2, (budget + other - 2 * c) // d + 1):
            result = minimum(s, budget, 2 * c + d * s - other)
            if result is not None and (best is None or result < best):
                best = result
        return best

    @cache
    def refined_minimum(parts, total, extras, saving):
        """Fix the total contacts and total extra clique size, hence also the slack."""
        if total > parts * c or extras > parts * g:
            return None
        if parts == 0:
            return Fraction(0), ()
        best = None
        for j in range(min(g, extras) + 1):
            capacity = (low + j) * (c - j) - max(0, saving - j)
            rate = Fraction(2 * (g - j), capacity)
            for x in range(min(c, total) + 1):
                tail = refined_minimum(parts - 1, total - x, extras - j, saving)
                if tail is not None:
                    cost, choices = tail
                    trial = cost + x * rate, ((j, x),) + choices
                    if best is None or trial < best:
                        best = trial
        return best

    @cache
    def refined_obstruction(budget, other):
        best = None
        for s in range(2, (budget + other - 2 * c) // d + 1):
            need = 2 * c + d * s - other
            for total in range(need, min(budget, s * c) + 1):
                for extras in range(min(total - need, s * g) + 1):
                    slack = total - need - extras
                    saving = low - other - 1 - slack
                    result = refined_minimum(s, total, extras, saving)
                    if result is not None and (best is None or result < best):
                        best = result
        return best

    def charge(count, excess, budget, other, case, w):
        result = obstruction(budget, other)
        if result is None:
            return
        if refine and count * result[0] < excess:
            result = refined_obstruction(budget, other)
            if result is None:
                raise ArithmeticError("inconsistent feasibility checks")
        cost, choices = result
        rows.append((count * cost / excess, excess + low - 1, case, w, other, choices))

    rows = []
    for p in range(low, degree + 2):
        excess = p - low + 1
        charge(p - degree + 2 * c + 3 * d, excess, degree - 1, 0, "blocked", 0)
        for w in range(1, 2 * c - 1):
            a = w if w <= c else w // 2
            for r in range(c - w + a):
                charge(p - a - c + r, excess, degree + 1 + w - p, r, "mixed", w)
    return min(rows) if rows else None


if __name__ == "__main__":
    print("gap  D   minimum paid / required     p  case  |W|  r   (j,x) by clique")
    for gap in range(2, 8):
        for cap in range(6 * gap + 3, 7 * gap + 2):
            row = worst_case(gap, cap)
            print(gap, cap, *(row if row else ("no exceptional set",)))
            if row and row[0] < 1:
                raise ArithmeticError((gap, cap, row))
    print("Without the refinement", 7, 45, worst_case(7, 45, refine=False))
    limit = worst_case(8, 51)
    print("First shortfall in the refined estimate", 8, 51, limit)
    if limit is None or limit[0] != Fraction(896, 935):
        raise ArithmeticError(limit)
