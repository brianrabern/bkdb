#!/usr/bin/env python3
"""
Independent brute-force test of the *static* fact statements used by model.py, on real graphs.

Graphs: n = 10..12 vertices, not 8-colourable (K9 plus extra vertices with random neighbourhoods, and complements
of sparse random graphs).  For each graph ALL partitions (v; S0, S1, S3) of V - v with S0, S1 3-colourable and S3
bipartite are enumerated; the size-first minimum ones (|S3| maximum, then sigma = edges inside parts minimum) are
kept, and on each of them the following statements are checked for the uncoloured vertex v:

  F1  d_S0(v) >= 3, d_S1(v) >= 3, d_S3(v) >= 2                                   [colouring]
  F2a d_Sq(v) = 3 (q a 3-part)  =>  N_Sq(v) is a K3 and a whole component of G[Sq]   [Lemma 4(2)]
  F2b d_S3(v) = 2  =>  both neighbours have exactly one neighbour in S3, same component [Lemma 4(2), r = 2]
  F3  T a K3 whole component of Sq: v complete to T, or v has >= 3 neighbours in Sq - T [Lemma 6(a)]
  F4  x in S0 u S1  =>  G[S3 + x] is not bipartite                                [C1]
  F4' x in S0 u S1, {y1,y2} a K2 whole component of S3, x adjacent to exactly one of them => d_S3(x) >= 3
  F5  x in Si, k the other 3-part, d_Sk(x) <= 2  =>  d_Si(x) <= d_Sk(x)           [shift between 3-parts]
  F6  x in a part A, d_{A-x}(v) <= 2 (A a 3-part) or <= 1 (A = S3)  =>  d_A(x) <= d_{A-x}(v)   [no sigma-lowering exchange]
  F7  d_Sq(v) = 3, x in N_Sq(v)  =>  (x; Sq - x + v, ...) is again size-first minimum   [virtual move]

This tests the statements, not the CP-SAT encoding, and not the dynamic facts (clubs, S3F, departed originals).
The graphs are dense (they contain or nearly contain K9), so the statements are exercised in a narrow regime.
"""
import random, sys, itertools, collections


def popc(x):
    return bin(x).count('1')


def analyse(n, adj):
    N = 1 << n
    low = [0] * N
    edges = [0] * N
    indep = [True] * N
    for S in range(1, N):
        b = (S & -S).bit_length() - 1
        low[S] = b
        r = S & (S - 1)
        e = popc(adj[b] & r)
        edges[S] = edges[r] + e
        indep[S] = indep[r] and e == 0
    # bipartite: S - I independent for some independent I containing the lowest vertex
    bip = [True] * N
    col3 = [True] * N
    chi = [0] * N
    for S in range(1, N):
        b = 1 << low[S]
        rest = S ^ b
        okb = ok3 = False
        best = 99
        sub = rest
        while True:
            I = sub | b
            if indep[I]:
                R = S ^ I
                if indep[R]:
                    okb = True
                if bip[R]:
                    ok3 = True
                if chi[R] + 1 < best:
                    best = chi[R] + 1
            if sub == 0:
                break
            sub = (sub - 1) & rest
        bip[S], col3[S], chi[S] = okb, ok3, best
    return edges, bip, col3, chi


def components(mask, adj):
    comps = []
    rem = mask
    while rem:
        b = rem & -rem
        comp = b
        fr = b
        while fr:
            v = (fr & -fr).bit_length() - 1
            fr &= fr - 1
            new = adj[v] & mask & ~comp
            comp |= new
            fr |= new
        comps.append(comp)
        rem &= ~comp
    return comps


def test_graph(n, adj, stats):
    edges, bip, col3, chi = analyse(n, adj)
    full = (1 << n) - 1
    if chi[full] <= 8:
        return False
    best = None
    mins = []
    for v in range(n):
        rest = full ^ (1 << v)
        S3 = rest
        while True:
            if bip[S3]:
                r2 = rest ^ S3
                S0 = r2
                while True:
                    S1 = r2 ^ S0
                    if col3[S0] and col3[S1]:
                        key = (-popc(S3), edges[S0] + edges[S1] + edges[S3])
                        if best is None or key < best:
                            best, mins = key, []
                        if key == best:
                            mins.append((v, S0, S1, S3))
                    if S0 == 0:
                        break
                    S0 = (S0 - 1) & r2
            if S3 == 0:
                break
            S3 = (S3 - 1) & rest
    minset = set(mins)
    stats['graphs'] += 1
    stats['minparts'] += len(mins)

    def fail(name, info):
        stats['FAIL ' + name] += 1
        if stats['FAIL ' + name] <= 3:
            print('VIOLATION', name, 'n=%d' % n, 'adj=%s' % adj, info)

    for (v, S0, S1, S3) in mins:
        parts = {0: S0, 1: S1, 3: S3}
        d = {p: popc(adj[v] & parts[p]) for p in parts}
        if not (d[0] >= 3 and d[1] >= 3 and d[3] >= 2):
            fail('F1', (v, S0, S1, S3))
        for q in (0, 1):
            Sq = parts[q]
            Nq = adj[v] & Sq
            comps = components(Sq, adj)
            if d[q] == 3:
                stats['F2a applies'] += 1
                ok = (Nq in comps) and edges[Nq] == 3
                if not ok:
                    fail('F2a', (v, S0, S1, S3, q))
                else:
                    # F7 virtual move
                    for x in range(n):
                        if Nq >> x & 1:
                            newq = (Sq ^ (1 << x)) | (1 << v)
                            other = parts[1 - q]
                            np_ = (x, newq, other, S3) if q == 0 else (x, other, newq, S3)
                            stats['F7 applies'] += 1
                            if not (col3[newq] and np_ in minset):
                                fail('F7', (v, S0, S1, S3, q, x))
            for T in comps:
                if popc(T) == 3 and edges[T] == 3:
                    stats['F3 applies'] += 1
                    inT = popc(adj[v] & T)
                    if not (inT == 3 or d[q] - inT >= 3):
                        fail('F3', (v, S0, S1, S3, q, T))
        c3 = components(S3, adj)
        if d[3] == 2:
            stats['F2b applies'] += 1
            N3 = adj[v] & S3
            ys = [y for y in range(n) if N3 >> y & 1]
            ok = all(popc(adj[y] & S3) == 1 for y in ys) and any((N3 & c) == N3 for c in c3)
            if not ok:
                fail('F2b', (v, S0, S1, S3))
        for x in range(n):
            xb = 1 << x
            if (S0 | S1) & xb:
                stats['F4 applies'] += 1
                if bip[S3 | xb]:
                    fail('F4', (v, S0, S1, S3, x))
                for c in c3:
                    if popc(c) == 2 and popc(adj[x] & c) == 1:
                        stats["F4' applies"] += 1
                        if popc(adj[x] & S3) < 3:
                            fail("F4'", (v, S0, S1, S3, x))
                i = 0 if S0 & xb else 1
                dk, di = popc(adj[x] & parts[1 - i]), popc(adj[x] & parts[i])
                if dk <= 2:
                    stats['F5 applies'] += 1
                    if di > dk:
                        fail('F5', (v, S0, S1, S3, x))
            for A, lim in ((0, 2), (1, 2), (3, 1)):
                if parts[A] & xb:
                    du = popc(adj[v] & parts[A] & ~xb)
                    if du <= lim:
                        stats['F6 applies'] += 1
                        if popc(adj[x] & parts[A]) > du:
                            fail('F6', (v, S0, S1, S3, x, A))
    return True


def main():
    rnd = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
    ngraphs = int(sys.argv[2]) if len(sys.argv) > 2 else 60
    stats = collections.Counter()
    tried = 0
    while stats['graphs'] < ngraphs and tried < 20 * ngraphs:
        tried += 1
        kind = rnd.choice(['k9plus', 'k9plus', 'compl', 'k8plus'])
        if kind == 'k9plus':
            n = rnd.choice([10, 11, 11])
            adj = [0] * n
            for x in range(9):
                for y in range(x + 1, 9):
                    adj[x] |= 1 << y
                    adj[y] |= 1 << x
            for x in range(9, n):
                for y in range(x):
                    if rnd.random() < rnd.choice([0.3, 0.5, 0.7]):
                        adj[x] |= 1 << y
                        adj[y] |= 1 << x
        elif kind == 'k8plus':
            # a K8 plus 3 or 4 vertices with dense random neighbourhoods (often 9-chromatic without a K9)
            n = rnd.choice([11, 12])
            adj = [0] * n
            for x in range(8):
                for y in range(x + 1, 8):
                    adj[x] |= 1 << y
                    adj[y] |= 1 << x
            for x in range(8, n):
                for y in range(x):
                    if rnd.random() < 0.8:
                        adj[x] |= 1 << y
                        adj[y] |= 1 << x
        else:
            n = rnd.choice([10, 11])
            adj = [((1 << n) - 1) ^ (1 << x) for x in range(n)]
            for _ in range(rnd.choice([1, 2, 3, 4])):
                x, y = rnd.sample(range(n), 2)
                adj[x] &= ~(1 << y)
                adj[y] &= ~(1 << x)
        test_graph(n, adj, stats)
    print('tried', tried)
    for k in sorted(stats):
        print('%-14s %d' % (k, stats[k]))


if __name__ == '__main__':
    main()
