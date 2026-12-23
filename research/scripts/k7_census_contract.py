#!/usr/bin/env python3
"""Census of docs/TOWARD_BK9.md section 9 with one more reduction: identify a clique vertex with an outside vertex.

Setting: G a minimum-order counterexample to Borodin-Kostochka at 9 (so every graph with fewer vertices,
maximum degree <= 9 and no K9 is 8-colourable) in which a vertex outside a K8 has at most one neighbour in it
(Cranston-Rabern, quoted).  F = a K7 Q of degree-9 vertices plus m outside vertices, induced.

Plain test (research/scripts/k7_census.py): F is colourable from lists of size d_F(v) - 1 (Alon-Tarsi).

New test: take q in Q and an outside vertex y of the configuration, not adjacent, with d_F(q) + d_F(y) >= 9.
Delete F - {q, y} and identify q with y.  The new vertex has degree <= (9 - d_F(q)) + (9 - d_F(y)) <= 9; a K9
through it would be a K8 of G with q and y outside it and together adjacent to all eight, which is excluded;
the graph has fewer vertices.  So it is 8-colourable: G - (F - {q, y}) has an 8-colouring in which q and y
have the same colour.  The rest F'' = F - {q, y} then has lists of size d_F''(v) - 1, plus one for every vertex
adjacent to both q and y.  If F'' is colourable from such lists (Alon-Tarsi), G is 8-colourable: reducible.

Output: counts for m = 1..4 and data/k7_census_contract.json.  Needs gcc.  About one minute.
"""
import json, os, subprocess, sys, tempfile, time
from collections import defaultdict
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import k7_census as kc

C_GENERAL = r'''
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
/* input lines: K m  mask_0..mask_{K-1}  ne  (a b)*ne  cap_0..cap_{K+m-1}
   a clique on K <= 8 vertices, m outside vertices; mask_q = outside neighbours of clique vertex q;
   edges among outside vertices; cap_v = (list size of v) - 1.  Output 1 if some monomial of the graph
   polynomial with all exponents <= cap has a nonzero coefficient. */
#define MAXT (1u << 24)
static uint64_t *tk; static int64_t *tc; static unsigned char *tu;
static uint64_t *ck, *nk; static int64_t *cc, *nc;
static inline size_t hh(uint64_t k, size_t mask) { k ^= k >> 33; k *= 0xff51afd7ed558ccdULL; k ^= k >> 29; return k & mask; }
static int (*perm)[8]; static int *sgn; static int np, curK = -1;
static void gen(int *p, int k, int K, int s) {
  if (k == K) { memcpy(perm[np], p, K * sizeof(int)); sgn[np++] = s; return; }
  for (int i = k; i < K; i++) { int t = p[k]; p[k] = p[i]; p[i] = t; gen(p, k + 1, K, i == k ? s : -s); t = p[k]; p[k] = p[i]; p[i] = t; }
}
int main(void) {
  tk = malloc((size_t)MAXT * 8); tc = malloc((size_t)MAXT * 8); tu = malloc(MAXT);
  size_t CAPV = MAXT / 2; ck = malloc(CAPV * 8); nk = malloc(CAPV * 8); cc = malloc(CAPV * 8); nc = malloc(CAPV * 8);
  perm = malloc(40320 * sizeof(*perm)); sgn = malloc(40320 * sizeof(int));
  int K, m;
  while (scanf("%d %d", &K, &m) == 2) {
    if (K != curK) { int p0[8] = {0,1,2,3,4,5,6,7}; np = 0; gen(p0, 0, K, 1); curK = K; }
    int masks[8], ne, ea[128], eb[128], eu[256], ev[256], E = 0, capv[32], n = K + m;
    for (int q = 0; q < K; q++) if (scanf("%d", &masks[q]) != 1) return 3;
    if (scanf("%d", &ne) != 1) return 3;
    for (int i = 0; i < ne; i++) if (scanf("%d %d", &ea[i], &eb[i]) != 2) return 3;
    for (int q = 0; q < K; q++) for (int j = 0; j < m; j++) if (masks[q] >> j & 1) { eu[E] = q; ev[E++] = K + j; }
    for (int i = 0; i < ne; i++) { eu[E] = K + ea[i]; ev[E++] = K + eb[i]; }
    int ok = 1, sum = 0;
    for (int v = 0; v < n; v++) { if (scanf("%d", &capv[v]) != 1) return 3; if (capv[v] > 7) capv[v] = 7; if (capv[v] < 0) ok = 0; sum += capv[v]; }
    if (sum < K * (K - 1) / 2 + E) ok = 0;
    size_t cnt = 0;
    if (ok) {
      for (int i = 0; i < np; i++) {
        int good = 1; uint64_t key = 0;
        for (int q = 0; q < K; q++) { if (perm[i][q] > capv[q]) { good = 0; break; } key |= (uint64_t)perm[i][q] << (3 * q); }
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


def run_general(exe, jobs):
    """jobs: (K, m, masks[K], edges, caps)."""
    if not jobs:
        return []
    lines = [f"{K} {m} " + " ".join(map(str, mm)) + f" {len(gg)} " + " ".join(f"{x} {y}" for x, y in gg)
             + " " + " ".join(map(str, caps)) for K, m, mm, gg, caps in jobs]
    r = subprocess.run([exe], input="\n".join(lines) + "\n", capture_output=True, text=True)
    if r.returncode != 0:
        raise RuntimeError(r.stderr)
    return [bool(int(x)) for x in r.stdout.split()]


def plain_job(mm, m, gg):
    d = [6 + bin(mm[q]).count("1") for q in range(7)] + \
        [sum((mm[q] >> j) & 1 for q in range(7)) + sum(1 for e in gg if j in e) for j in range(m)]
    return (7, m, list(mm), list(gg), [x - 2 for x in d])


def contraction_jobs(mm, m, gg):
    jobs = []
    dN = [sum(1 for e in gg if j in e) for j in range(m)]
    w = [sum((mm[q] >> j) & 1 for q in range(7)) for j in range(m)]
    for y in range(m):
        for qp in range(7):
            if mm[qp] >> y & 1:
                continue                                  # q and y must be non-adjacent
            if 6 + bin(mm[qp]).count("1") + w[y] + dN[y] < 9:
                continue                                  # the identified vertex must have degree <= 9
            Qr = [q for q in range(7) if q != qp]
            keep = [j for j in range(m) if j != y]
            idx = {j: i for i, j in enumerate(keep)}
            masks = [sum(((mm[q] >> j) & 1) << idx[j] for j in keep) for q in Qr]
            edges = [(idx[a], idx[b]) for a, b in gg if a != y and b != y]
            caps = []
            for i, q in enumerate(Qr):
                dq = 5 + bin(masks[i]).count("1")
                caps.append(dq - 2 + (1 if mm[q] >> y & 1 else 0))
            for j in keep:
                adj_q = (mm[qp] >> j) & 1
                adj_y = 1 if any(set(e) == {j, y} for e in gg) else 0
                dj = (w[j] - adj_q) + (dN[j] - adj_y)
                caps.append(dj - 2 + (1 if adj_q and adj_y else 0))
            jobs.append((6, m - 1, masks, edges, caps))
    return jobs


def main():
    t0 = time.time()
    tmp = tempfile.mkdtemp()
    src = os.path.join(tmp, "atg.c"); exe = os.path.join(tmp, "atg")
    open(src, "w").write(C_GENERAL)
    subprocess.run(["gcc", "-O3", "-o", exe, src], check=True)
    allc, plain, both = {}, {0: set()}, {0: set()}
    out = {"counts": {}, "profiles": {}, "survivors": {}}
    for m in (1, 2, 3, 4):
        allc[m] = list(kc.configs(m))
        has = [m > 1 and any(kc.sub(mm, m, gg, d) in plain[m - 1] for d in range(m)) for mm, gg in allc[m]]
        todo = [c for c, h in zip(allc[m], has) if not h]
        res = run_general(exe, [plain_job(mm, m, gg) for mm, gg in todo])
        plain[m] = set(c for c, h in zip(allc[m], has) if h) | set(c for c, r in zip(todo, res) if r)
        has2 = [m > 1 and any(kc.sub(mm, m, gg, d) in both[m - 1] for d in range(m)) for mm, gg in allc[m]]
        todo2 = [c for c, h in zip(allc[m], has2) if not h and c not in plain[m]]
        jobs, owner = [], []
        for i, (mm, gg) in enumerate(todo2):
            for jb in contraction_jobs(mm, m, gg):
                jobs.append(jb); owner.append(i)
        res2 = run_general(exe, jobs)
        hit = set(owner[i] for i, r in enumerate(res2) if r)
        both[m] = set(c for c, h in zip(allc[m], has2) if h) | plain[m] | set(todo2[i] for i in hit)
        prof = defaultdict(lambda: [0, 0])
        for c in allc[m]:
            wt = kc.weights(c[0], m); prof[wt][0] += 1; prof[wt][1] += c not in both[m]
        n = len(allc[m])
        print(f"m={m}: {n} configurations; excluded by lists alone {len(plain[m])}; "
              f"with the identification {len(both[m])}; surviving {n - len(both[m])}  [{time.time() - t0:.0f}s]")
        print("   surviving / total by numbers of neighbours in the K7:",
              {"".join(map(str, w)): f"{v[1]}/{v[0]}" for w, v in sorted(prof.items(), reverse=True)})
        out["counts"][str(m)] = {"configurations": n, "excluded_plain": len(plain[m]),
                                 "excluded_with_identification": len(both[m])}
        out["profiles"][str(m)] = {"".join(map(str, w)): {"total": v[0], "surviving": v[1]} for w, v in prof.items()}
        if m <= 3:
            out["survivors"][str(m)] = [[list(a), [list(e) for e in b]] for a, b in allc[m] if (a, b) not in both[m]]
    dst = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "data", "k7_census_contract.json")
    json.dump(out, open(dst, "w"), separators=(",", ":"))
    print("wrote", os.path.normpath(dst))


if __name__ == "__main__":
    main()
