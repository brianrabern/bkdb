"""Exact arithmetic behind docs/FOR_K6_FREE.md sections 4-6 (and docs/archive/FRAME.md sections 6-8).

    python3 research/scripts/frame_arith.py

Standard library only; a few seconds.  Nothing here is a proof: the script evaluates, with exact
fractions, the counting inequalities that the notes derive from two quoted theorems:

  * Gallai: in a c-critical graph the vertices of degree c - 1 induce a graph whose blocks are
    complete graphs or odd cycles;
  * Kostochka-Yancey: a c-critical graph that is not c-Ore has
        2|E| >= ((c + 1)(c - 2) n - y_c) / (c - 1),   y_c = max(2c - 6, c^2 - 5c + 2).

Throughout, c = k + 1, "high" = degree k + 1, "low" = degree k, and the graph is (k+1)-critical with
maximum degree at most k + 1, so 2|E| = k n + n_H.
"""
from fractions import Fraction as F
from math import ceil, floor, comb
from itertools import combinations


def y(c):
    return max(2 * c - 6, c * c - 5 * c + 2)


def lower_nH(k, n):
    """Least number of highs allowed by Kostochka-Yancey (graph not Ore)."""
    c = k + 1
    return ceil(F((c + 1) * (c - 2) * n - y(c), c - 1) - k * n)


def section1():
    print("1. every high has <= 1 high neighbour")
    for k in range(5, 16):
        feas = []
        for n in range(k + 2, 3000):
            eL = comb(k - 1, 2)                     # chi(L) >= k - 1 >= 4, so L contains K_{k-1}
            up = floor(F(k * n - 2 * eL, 2 * k))    # k n_H <= k n_L - 2 e(L)
            if lower_nH(k, n) <= up:
                feas.append(n)
        print(f"  k={k}: orders n >= k+2 surviving the count: {feas if feas else 'none'}; "
              f"closed form n <= {F(k * k - 3 * k - 6, k - 4)}")


def section2():
    print("2. every high has <= 2 high neighbours (so chi(H) <= 3)")
    for k in range(5, 31):
        feas = []
        for n in range(k + 2, 5000):
            eL = comb(k - 2, 2) if k - 2 >= 4 else 3  # K_{k-2}, or an odd cycle when k - 2 = 3
            up = floor(F(k * n - 2 * eL, 2 * k - 1))  # (k-1) n_H <= k n_L - 2 e(L)
            if lower_nH(k, n) <= up:
                feas.append(n)
        print(f"  k={k}: surviving orders: {feas if feas else 'none'}")


def section3():
    print("3. BK at 9: 9-critical, max degree 9, not K9; every degree-9 vertex has <= s degree-9 neighbours")
    k, N = 8, 200000
    for s in range(1, 8):
        feas = [n for n in range(10, N) if lower_nH(k, n) <= floor(F(k * n, 2 * k + 1 - s))]
        top = max(feas) if feas else None
        print(f"  s={s}: largest surviving order: "
              f"{'no bound (all n up to %d survive)' % (N - 1) if top == N - 1 else top}")


def Kc(c):
    V = list(range(c))
    return V, {frozenset(e) for e in combinations(V, 2)}


def compose(G1, G2):
    """All Ore compositions: delete an edge xy of G1, split a vertex z of G2 into z1, z2 of
    positive degree, identify x with z1 and y with z2."""
    V1, E1 = G1
    V2, E2 = G2
    m = max(V1) + 1
    V2r = [v + m for v in V2]
    E2r = {frozenset(v + m for v in e) for e in E2}
    out = []
    for e in E1:
        x, yv = tuple(e)
        for z in V2r:
            Nz = [next(iter(f - {z})) for f in E2r if z in f]
            rest = {f for f in E2r if z not in f}
            for r in range(1, len(Nz)):
                for S in combinations(Nz, r):
                    for (a, b) in ((x, yv), (yv, x)):
                        E = ((E1 - {e}) | rest | {frozenset((a, u)) for u in S}
                             | {frozenset((b, u)) for u in Nz if u not in S})
                        out.append((V1 + [v for v in V2r if v != z], E))
    return out


def degs(G):
    V, E = G
    d = {v: 0 for v in V}
    for e in E:
        for v in e:
            d[v] += 1
    return d


def section45():
    print("4. the Kostochka-Yancey bound is attained by K6 (c=6) and by K5 o K5 (c=5, 9 vertices):")
    print("  K6: 15 edges, bound", F(7 * 4 * 6 - 6 * 3, 10), "| K5 o K5: 19 edges, bound", F(6 * 3 * 9 - 5 * 2, 8))
    print("5. Ore compositions (brute force; the general statement is a two-line degree count):")
    for c in (5, 6, 7):
        K = Kc(c)
        lvl1 = compose(K, K)
        m1 = min(max(degs(g).values()) for g in lvl1)
        line = f"  c={c}: {len(lvl1)} compositions K_c o K_c on {2 * c - 1} vertices, smallest maximum degree {m1}"
        if c <= 6:
            reps = {}
            for g in lvl1:
                reps.setdefault(tuple(sorted(degs(g).values())), g)
            lvl2 = []
            for g in reps.values():
                lvl2 += compose(g, K) + compose(K, g)
            m2 = min(max(degs(g).values()) for g in lvl2)
            line += (f"; second level ({len(reps)} degree sequences, {len(lvl2)} compositions on "
                     f"{3 * c - 2} vertices): smallest maximum degree {m2}")
        print(line)


if __name__ == '__main__':
    section1()
    section2()
    section3()
    section45()
