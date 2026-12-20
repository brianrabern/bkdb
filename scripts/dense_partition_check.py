#!/usr/bin/env python3
"""Sanity check (not a proof) of the dense-partition statement of docs/TOWARD_BK9.md section 12.

Statement (from Haxell's theorem that a graph of maximum degree D is strongly (3D-1)-colourable): if the vertex
set of G splits into sets of size <= 8 such that every vertex has at most 3 neighbours outside its own set,
then G is 8-colourable.

Check: random graphs made of r disjoint K7 with random edges between different K7 so that every vertex gets
up to three of them, coloured exactly (backtracking, in C).  Every instance must be 8-colourable.
Controls: K9 (must fail), and the same graphs with 7 colours (allowed to fail).   Needs gcc.
"""
import os, random, subprocess, tempfile

C_SRC = r'''
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
static int n, k; static uint64_t adj[64]; static int col[64]; static long nodes;
static int solve(int done) {
  if (done == n) return 1;
  if (++nodes > 20000000L) return -1;
  int best = -1, bs = -1, bd = -1; int bmask = 0;
  for (int v = 0; v < n; v++) if (col[v] < 0) {
    int used = 0, deg = 0;
    for (uint64_t a = adj[v]; a; a &= a - 1) { int u = __builtin_ctzll(a); if (col[u] >= 0) used |= 1 << col[u]; else deg++; }
    int s = __builtin_popcount(used);
    if (s > bs || (s == bs && deg > bd)) { bs = s; bd = deg; best = v; bmask = used; }
  }
  if (bs == k) return 0;
  int maxc = 0; for (int v = 0; v < n; v++) if (col[v] + 1 > maxc) maxc = col[v] + 1;
  for (int c = 0; c < k && c <= maxc; c++) if (!(bmask >> c & 1)) {
    col[best] = c; int r = solve(done + 1); if (r) { if (r < 0) col[best] = -1; return r; } col[best] = -1;
  }
  return 0;
}
int main(void) {
  int m;
  while (scanf("%d %d %d", &n, &k, &m) == 3) {
    memset(adj, 0, sizeof adj);
    for (int i = 0; i < m; i++) { int a, b; if (scanf("%d %d", &a, &b) != 2) return 3; adj[a] |= 1ULL << b; adj[b] |= 1ULL << a; }
    for (int v = 0; v < n; v++) col[v] = -1;
    nodes = 0; printf("%d\n", solve(0));
  }
  return 0;
}
'''


def instance(r, rng):
    n = 7 * r
    edges = [(7 * p + i, 7 * p + j) for p in range(r) for i in range(7) for j in range(i + 1, 7)]
    deg = [0] * n; cross = set()
    cand = [(a, b) for a in range(n) for b in range(a + 1, n) if a // 7 != b // 7]
    rng.shuffle(cand)
    for a, b in cand:
        if deg[a] < 3 and deg[b] < 3:
            cross.add((a, b)); deg[a] += 1; deg[b] += 1
    return n, edges + sorted(cross), sum(1 for d in deg if d == 3)


def main():
    tmp = tempfile.mkdtemp(); src = os.path.join(tmp, "col.c"); exe = os.path.join(tmp, "col")
    open(src, "w").write(C_SRC); subprocess.run(["gcc", "-O3", "-o", exe, src], check=True)
    rng = random.Random(20261220)
    def solve(batch):
        text = "".join(f"{n} {k} {len(e)} " + " ".join(f"{a} {b}" for a, b in e) + "\n" for n, k, e in batch)
        return [int(x) for x in subprocess.run([exe], input=text, capture_output=True, text=True, check=True).stdout.split()]
    k9 = [(a, b) for a in range(9) for b in range(a + 1, 9)]
    print("control K9 with 8 colours (0 = not colourable):", solve([(9, 8, k9)])[0])
    for r, count in ((2, 2000), (3, 2000), (4, 2000), (6, 1000), (9, 500)):
        inst = [instance(r, rng) for _ in range(count)]
        full = sum(1 for n, e, f in inst if f == n)
        res8 = solve([(n, 8, e) for n, e, f in inst])
        res7 = solve([(n, 7, e) for n, e, f in inst])
        print(f"{r} K7s, {count} graphs ({full} with every vertex at three outside edges): "
              f"8-colourable {res8.count(1)}, not {res8.count(0)}, undecided {res8.count(-1)};  "
              f"with 7 colours: colourable {res7.count(1)}, not {res7.count(0)}, undecided {res7.count(-1)}")


if __name__ == "__main__":
    main()
