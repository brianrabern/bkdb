"""Local reducibility census around a K7 of degree-9 vertices (docs/TOWARD_BK9.md section 9).

    python3 research/scripts/k7_census.py [outdir]

Needs gcc.  About two minutes.  Writes outdir/k7_census.json (default: data/k7_census.json).

Setting.  G is a graph with maximum degree 9 in which every proper induced subgraph is 8-colourable
and G is not.  Q is a K7 whose vertices all have degree 9, so each has exactly three neighbours
outside Q.  A *configuration* is Q together with m outside vertices ("outsiders"), each with one,
two or three neighbours in Q, and a graph among the outsiders; it stands for the induced subgraph
F = G[Q + outsiders].  Colour G - F with 8 colours; a vertex v of F keeps at least
f(v) = 8 - (d_G(v) - d_F(v)) >= d_F(v) - 1 colours.  If F is f-choosable the colouring extends,
which is impossible, so F cannot occur as an induced subgraph.  We call F *reducible* when the
Alon-Tarsi criterion certifies f-choosability: the graph polynomial prod_{uv in E(F)} (x_u - x_v)
has a monomial with non-zero coefficient in which every exponent is at most f(v) - 1 = d_F(v) - 2.
A configuration is *excluded* if it is reducible or contains an excluded configuration on fewer
outsiders.  Only a sufficient test: a configuration that survives may still be impossible.

The polynomial is expanded exactly (64-bit integers; coefficients are bounded by 5040 * 2^18).
"""
import json
import os
import subprocess
import sys
import tempfile
import time
from collections import defaultdict
from itertools import combinations, combinations_with_replacement, permutations

C_SOURCE = r'''
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define MAXT (1u << 24)
static uint64_t *tk; static int64_t *tc; static unsigned char *tu;
static uint64_t *ck, *nk; static int64_t *cc, *nc;
static inline size_t hh(uint64_t k, size_t mask) { k ^= k >> 33; k *= 0xff51afd7ed558ccdULL; k ^= k >> 29; return k & mask; }
static int perm[5040][7], sgn[5040], np = 0;
static void gen(int *p, int k, int s) {
  if (k == 7) { memcpy(perm[np], p, 7 * sizeof(int)); sgn[np++] = s; return; }
  for (int i = k; i < 7; i++) { int t = p[k]; p[k] = p[i]; p[i] = t; gen(p, k + 1, i == k ? s : -s); t = p[k]; p[k] = p[i]; p[i] = t; }
}
/* input, one configuration per line: m, then for each of the 7 clique vertices a bitmask of its
   outsiders, then the number of edges among outsiders and the edges.  output: 1 if reducible. */
int main(void) {
  tk = malloc((size_t)MAXT * 8); tc = malloc((size_t)MAXT * 8); tu = malloc(MAXT);
  size_t CAPV = MAXT / 2; ck = malloc(CAPV * 8); nk = malloc(CAPV * 8); cc = malloc(CAPV * 8); nc = malloc(CAPV * 8);
  int p0[7] = {0,1,2,3,4,5,6}; gen(p0, 0, 1);
  int m;
  while (scanf("%d", &m) == 1) {
    int masks[7], ne, ea[128], eb[128], eu[256], ev[256], E = 0, dF[32] = {0}, capv[32], n = 7 + m;
    for (int q = 0; q < 7; q++) if (scanf("%d", &masks[q]) != 1) return 3;
    if (scanf("%d", &ne) != 1) return 3;
    for (int i = 0; i < ne; i++) if (scanf("%d %d", &ea[i], &eb[i]) != 2) return 3;
    for (int q = 0; q < 7; q++) dF[q] = 6;
    for (int q = 0; q < 7; q++) for (int j = 0; j < m; j++) if (masks[q] >> j & 1) { eu[E] = q; ev[E++] = 7 + j; dF[q]++; dF[7 + j]++; }
    for (int i = 0; i < ne; i++) { eu[E] = 7 + ea[i]; ev[E++] = 7 + eb[i]; dF[7 + ea[i]]++; dF[7 + eb[i]]++; }
    int ok = 1, sum = 0;
    /* exponent of v at most d_F(v) - 2; clamped to 7 (3 bits per vertex), which only loses certificates */
    for (int v = 0; v < n; v++) { capv[v] = dF[v] - 2; if (capv[v] > 7) capv[v] = 7; if (capv[v] < 0) ok = 0; sum += capv[v]; }
    if (sum < 21 + E) ok = 0;
    size_t cnt = 0;
    if (ok) {
      /* the polynomial of K7 is a Vandermonde determinant: one monomial per permutation */
      for (int i = 0; i < 5040; i++) {
        int good = 1; uint64_t key = 0;
        for (int q = 0; q < 7; q++) { if (perm[i][q] > capv[q]) { good = 0; break; } key |= (uint64_t)perm[i][q] << (3 * q); }
        if (good) { ck[cnt] = key; cc[cnt++] = sgn[i]; }
      }
      for (int e = 0; e < E && cnt; e++) {
        size_t sz = 1024; while (sz < 4 * cnt) sz <<= 1;
        if (sz > MAXT) { fprintf(stderr, "too big\n"); return 2; }
        size_t mask = sz - 1; memset(tu, 0, sz);
        int u = eu[e], v = ev[e];
        for (size_t i = 0; i < cnt; i++) {
          uint64_t k = ck[i]; int64_t c = cc[i];
          for (int side = 0; side < 2; side++) {
            int w = side ? v : u;
            if ((int)((k >> (3 * w)) & 7) >= capv[w]) continue;
            uint64_t k2 = k + ((uint64_t)1 << (3 * w)); int64_t c2 = side ? -c : c;
            size_t j = hh(k2, mask);
            while (tu[j] && tk[j] != k2) j = (j + 1) & mask;
            if (!tu[j]) { tu[j] = 1; tk[j] = k2; tc[j] = 0; }
            tc[j] += c2;
          }
        }
        size_t nn = 0;
        for (size_t j = 0; j < sz; j++) if (tu[j] && tc[j]) { nk[nn] = tk[j]; nc[nn++] = tc[j]; }
        uint64_t *t1 = ck; ck = nk; nk = t1; int64_t *t2 = cc; cc = nc; nc = t2; cnt = nn;
      }
      ok = cnt > 0;
    }
    printf("%d\n", ok);
  }
  return 0;
}
'''


def build(tmp):
    src = os.path.join(tmp, "at.c")
    exe = os.path.join(tmp, "at")
    open(src, "w").write(C_SOURCE)
    subprocess.run(["gcc", "-O3", "-o", exe, src], check=True)
    return exe


def run(exe, cfgs, m):
    lines = [f"{m} " + " ".join(map(str, mm)) + f" {len(gg)} " + " ".join(f"{a} {b}" for a, b in gg) for mm, gg in cfgs]
    r = subprocess.run([exe], input="\n".join(lines) + "\n", capture_output=True, text=True, check=True)
    return [bool(int(x)) for x in r.stdout.split()]


def canon(masks, m, gN):
    """Canonical form: the multiset of the seven masks is invariant under permuting Q; minimise over
    the permutations of the outsiders."""
    best = None
    for perm in permutations(range(m)):
        mm = tuple(sorted(sum(((mk >> j) & 1) << perm[j] for j in range(m)) for mk in masks))
        gg = tuple(sorted(tuple(sorted((perm[a], perm[b]))) for a, b in gN))
        if best is None or (mm, gg) < best:
            best = (mm, gg)
    return best


def configs(m):
    allpairs = list(combinations(range(m), 2))
    seen = set()
    for masks in combinations_with_replacement(range(2 ** m), 7):
        if any(bin(mk).count("1") > 3 for mk in masks):
            continue                                    # a vertex of Q has at most 3 outside neighbours
        col = [sum((mk >> j) & 1 for mk in masks) for j in range(m)]
        if any(c < 1 or c > 3 for c in col):
            continue                                    # an outsider has 1, 2 or 3 neighbours in Q
        for r in range(len(allpairs) + 1):
            for gN in combinations(allpairs, r):
                key = canon(masks, m, gN)
                if key not in seen:
                    seen.add(key)
                    yield key


def sub(masks, m, gN, drop):
    keep = [j for j in range(m) if j != drop]
    idx = {j: i for i, j in enumerate(keep)}
    mm = [sum(((mk >> j) & 1) << idx[j] for j in keep) for mk in masks]
    gg = [(idx[a], idx[b]) for a, b in gN if a != drop and b != drop]
    return canon(mm, m - 1, gg)


def weights(mm, m):
    return tuple(sorted((sum((mk >> j) & 1 for mk in mm) for j in range(m)), reverse=True))


def nbsets(mm, m):
    return [frozenset(q for q in range(7) if mm[q] >> j & 1) for j in range(m)]


def main():
    outdir = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))), "data")
    os.makedirs(outdir, exist_ok=True)
    t0 = time.time()
    with tempfile.TemporaryDirectory() as tmp:
        exe = build(tmp)
        allc, red, excl, minimal = {}, {}, {0: set()}, {}
        for m in (1, 2, 3, 4):
            allc[m] = list(configs(m))
            has_sub = [m > 1 and any(sub(mm, m, gg, d) in excl[m - 1] for d in range(m)) for mm, gg in allc[m]]
            todo = [c for c, h in zip(allc[m], has_sub) if not h]
            res = run(exe, todo, m)
            minimal[m] = [c for c, r in zip(todo, res) if r]
            excl[m] = set(c for c, h in zip(allc[m], has_sub) if h) | set(minimal[m])
            print(f"m={m}: {len(allc[m])} configurations; minimal reducible {len(minimal[m])}; "
                  f"excluded {len(excl[m])}; surviving {len(allc[m]) - len(excl[m])}   [{time.time() - t0:.0f}s]")
    print("\nTwo outsiders, reducible:")
    for mm, gg in minimal[2]:
        ns = nbsets(mm, 2)
        print("   K7-neighbours", [sorted(s) for s in ns], "adjacent" if gg else "non-adjacent", "| common:", len(ns[0] & ns[1]))
    print("\nThree outsiders with three K7-neighbours each: surviving configurations")
    n333 = 0
    for c in allc[3]:
        mm, gg = c
        if weights(mm, 3) != (3, 3, 3):
            continue
        n333 += 1
        if c not in excl[3]:
            ns = nbsets(mm, 3)
            print("   K7-neighbours", [sorted(s) for s in ns], "edges among them", list(gg))
    print("   (out of", n333, ")")
    for m in (3, 4):
        prof = defaultdict(lambda: [0, 0])
        for c in allc[m]:
            w = weights(c[0], m)
            prof[w][0] += 1
            prof[w][1] += c not in excl[m]
        print(f"\nm={m}: numbers of K7-neighbours of the outsiders -> surviving / total")
        for w in sorted(prof, reverse=True):
            print("  ", w, prof[w][1], "/", prof[w][0])
    out = {"format": "each configuration: [masks, edges]; masks[q] = bitmask of the outsiders adjacent to clique vertex q; edges among outsiders",
           "minimal_reducible": {str(m): [[list(a), [list(e) for e in b]] for a, b in minimal[m]] for m in minimal},
           "counts": {str(m): {"configurations": len(allc[m]), "excluded": len(excl[m])} for m in allc}}
    json.dump(out, open(os.path.join(outdir, "k7_census.json"), "w"))
    print("\nwrote", os.path.join(outdir, "k7_census.json"))


if __name__ == "__main__":
    main()
