"""The census of research/scripts/k7_census.py one level down (docs/TOWARD_BK9.md section 11).

    python3 research/scripts/k7_census_low.py

Needs gcc; a few seconds.

Setting.  F is a set that is not 7-colourable while every F - u is, with all degrees 7 or 8 (as
given by `exists_low_critical` in proofs/k6-free-additions/Drop.lean).  Q is a K7 inside F.  Clique
vertex 0 is v: degree 7 in F, so exactly one neighbour of F outside Q.  The other clique vertices
have one or two neighbours of F outside Q; the lists are smallest when they have two, and that is
what is assumed.  Outside vertices have one, two or three neighbours in Q and are assumed to have
degree 8 in F (smallest lists).  After colouring F - F' a vertex u of F' keeps at least
7 - (d_F(u) - d_F'(u)) colours.  A configuration is reducible if the Alon-Tarsi criterion certifies
that F' can then always be coloured.
"""
import os
import subprocess
import sys
import tempfile
import time
from itertools import combinations, combinations_with_replacement, permutations

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from k7_census import C_SOURCE  # noqa: E402

OLD = "for (int v = 0; v < n; v++) { capv[v] = dF[v] - 2; if (capv[v] > 7) capv[v] = 7; if (capv[v] < 0) ok = 0; sum += capv[v]; }"
NEW = "for (int v = 0; v < n; v++) { if (scanf(\"%d\", &capv[v]) != 1) return 3; if (capv[v] > 7) capv[v] = 7; if (capv[v] < 0) ok = 0; sum += capv[v]; }"
assert C_SOURCE.count(OLD) == 1


def caps_F(mm, m, gg):
    caps = []
    for q in range(7):
        nq = bin(mm[q]).count("1")
        o = 1 if q == 0 else 2                 # neighbours in F outside Q
        caps.append(6 - o + nq)                # list size 7 - o + nq, exponent at most one less
    for j in range(m):
        dj = sum((mm[q] >> j) & 1 for q in range(7)) + sum(1 for e in gg if j in e)
        caps.append(dj - 2)                    # outsider of degree 8 in F: list size d_F' - 1
    return caps


def canon_v(masks, m, gN):
    best = None
    for perm in permutations(range(m)):
        pm = [sum(((mk >> j) & 1) << perm[j] for j in range(m)) for mk in masks]
        key = (pm[0], tuple(sorted(pm[1:])), tuple(sorted(tuple(sorted((perm[x], perm[y]))) for x, y in gN)))
        if best is None or key < best:
            best = key
    return best


def configs_v(m):
    allpairs = list(combinations(range(m), 2))
    seen = set()
    for m0 in [0] + [1 << j for j in range(m)]:                       # v has at most one outsider
        for rest in combinations_with_replacement(range(2 ** m), 6):
            if any(bin(mk).count("1") > 2 for mk in rest):
                continue                                              # at most two outsiders in F
            masks = (m0,) + rest
            col = [sum((mk >> j) & 1 for mk in masks) for j in range(m)]
            if any(c < 1 or c > 3 for c in col):
                continue
            for r in range(len(allpairs) + 1):
                for gN in combinations(allpairs, r):
                    key = canon_v(masks, m, gN)
                    if key not in seen:
                        seen.add(key)
                        yield key


def sub_v(key, m, drop):
    masks = (key[0],) + key[1]
    keep = [j for j in range(m) if j != drop]
    idx = {j: i for i, j in enumerate(keep)}
    mm = [sum(((mk >> j) & 1) << idx[j] for j in keep) for mk in masks]
    g2 = [(idx[x], idx[y]) for x, y in key[2] if x != drop and y != drop]
    return canon_v(mm, m - 1, g2)


def main():
    t0 = time.time()
    with tempfile.TemporaryDirectory() as tmp:
        src, exe = os.path.join(tmp, "atc.c"), os.path.join(tmp, "atc")
        open(src, "w").write(C_SOURCE.replace(OLD, NEW))
        subprocess.run(["gcc", "-O3", "-o", exe, src], check=True)
        excl, allv, minimal = {0: set()}, {}, {}
        for m in (1, 2, 3):
            allv[m] = list(configs_v(m))
            has = [m > 1 and any(sub_v(k, m, d) in excl[m - 1] for d in range(m)) for k in allv[m]]
            todo = [k for k, h in zip(allv[m], has) if not h]
            lines = []
            for k in todo:
                mm = (k[0],) + k[1]
                lines.append(f"{m} " + " ".join(map(str, mm)) + f" {len(k[2])} " + " ".join(f"{x} {y}" for x, y in k[2])
                             + " " + " ".join(map(str, caps_F(mm, m, k[2]))))
            r = subprocess.run([exe], input="\n".join(lines) + "\n", capture_output=True, text=True, check=True)
            res = [bool(int(x)) for x in r.stdout.split()]
            minimal[m] = [k for k, x in zip(todo, res) if x]
            excl[m] = set(k for k, h in zip(allv[m], has) if h) | set(minimal[m])
            withv = [k for k in allv[m] if k[0] != 0]
            print(f"m={m}: {len(allv[m])} configurations; minimal reducible {len(minimal[m])}; excluded {len(excl[m])}; "
                  f"surviving {len(allv[m]) - len(excl[m])}; containing v's outside neighbour: "
                  f"{sum(1 for k in withv if k not in excl[m])} of {len(withv)} survive   [{time.time() - t0:.0f}s]")
    print("\nminimal reducible with two outside vertices (0 = v):")
    for k in minimal[2]:
        masks = (k[0],) + k[1]
        nb = [sorted(q for q in range(7) if masks[q] >> j & 1) for j in range(2)]
        print("   clique-neighbours", nb, "adjacent" if k[2] else "non-adjacent")


if __name__ == "__main__":
    main()
