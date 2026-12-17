#!/usr/bin/env python3
"""Round 3: independent brute force for the Structure Lemma (research/swap/twinall/README.md, section 4).
Uses only the facts the hand proof uses, nothing from twinall.py:

 Part A (parts).  Twin x_i (i = 1..L-1) lies in a 3-part p_i.  Lemma S / T1 gives: c_{i-1} and c_{i+1} have >= 4
   neighbours in p_i.  A cycle vertex has 2 neighbours on D, >= 3 in each 3-part and degree <= 9, so it has four
   neighbours in at most one 3-part ("four-part" f_k in {None, 0, 1}).  Enumerate all (p, f) and list the solutions.

 Part B (clubs).  All twins in P_b, every c_k has exactly 4 neighbours in P_b.  Every twin lies in a K3 full
   component (club) of P_b.  Enumerate every set partition of the twins into blocks of size <= 3 (twins in a block are
   club-mates; a block of size s has 3 - s further 'extra' vertices, whose adjacency to the cycle is free).
   Column k (the P_b-neighbourhood of c_k) consists of the twins x_{k-1}, x_k, x_{k+1} that exist, a set of extras, and
   n anonymous vertices outside all twin clubs, 4 in total.  Facts:
     6(a)  if c_k has >= 2 neighbours in a club, it is joined to the club;
     5(a)  some component of P_b contains >= 3 neighbours of c_k  (else P_b + c_k is 3-colourable):
           a whole twin club inside the column, or n >= 3 (anonymous vertices may share a component).
   The facts are per column, so a club structure is feasible iff every column has a feasible completion.
   Claim tested: every feasible structure has club-mates x_j, x_{j+1} for some j; for L = 5 they are x_2, x_3."""
import itertools, sys

def part_A(L):
    sols = []
    for p in itertools.product((0, 1), repeat=L - 1):            # p[i-1] = part of x_i
        f = {}; ok = True
        for i in range(1, L):
            for k in ((i - 1) % L, (i + 1) % L):
                if f.setdefault(k, p[i - 1]) != p[i - 1]: ok = False
        if ok: sols.append((p, f))
    return sols

def set_partitions(items, maxblock=3):
    if not items: yield []; return
    first, rest = items[0], items[1:]
    for k in range(0, maxblock):
        for others in itertools.combinations(rest, k):
            block = [first] + list(others); remaining = [x for x in rest if x not in others]
            for sub in set_partitions(remaining, maxblock): yield [block] + sub

def column_feasible(L, k, blocks):
    twins_here = [i for i in ((k - 1) % L, k, (k + 1) % L) if 1 <= i <= L - 1]
    # per club: number of twins adjacent to c_k (fixed) and number of extras (free: adjacent or not)
    info = []
    for b in blocks:
        t_adj = sum(1 for i in b if i in twins_here); info.append((t_adj, len(b), 3 - len(b)))
    for choice in itertools.product(*[range(e + 1) for _, _, e in info]):   # how many extras of each club are adjacent
        named = len(twins_here) + sum(choice); n = 4 - named
        if n < 0: continue
        ok = True; whole = False
        for (t_adj, size, e), ch in zip(info, choice):
            inclub = t_adj + ch
            if inclub >= 2 and not (t_adj == size and ch == e): ok = False     # 6(a): joined needs ALL twins of the block adjacent and all extras
            if t_adj == size and ch == e: whole = True
        if ok and (whole or n >= 3): return True
    return False

def part_B(L):
    twins = list(range(1, L)); feas = []; total = 0
    for blocks in set_partitions(twins):
        total += 1
        if all(column_feasible(L, k, blocks) for k in range(L)): feas.append(blocks)
    return total, feas

if __name__ == '__main__':
    for L in (5, 7, 9, 11):
        A = part_A(L)
        const = all(len(set(p)) == 1 for p, f in A); allfour = all(len(f) == L for p, f in A)
        print('L=%d  Part A: %d consistent part assignments; all twins in one part: %s; every c_k has a four-part equal to it: %s' % (L, len(A), const, allfour and all(set(f.values()) == set(p) for p, f in A)))
        total, feas = part_B(L)
        consec = [b for b in feas if any(j in blk and j + 1 in blk for blk in b for j in range(1, L - 1))]
        print('      Part B: %d club structures, %d feasible, %d of them with consecutive twins as mates, counterexamples: %d' % (total, len(feas), len(consec), len(feas) - len(consec)))
        if L == 5:
            print('      feasible structures for L = 5:', feas, '| x2,x3 mates in all:', all(any(2 in blk and 3 in blk for blk in b) for b in feas))
        if L == 7:
            js = sorted(set(j for b in feas for blk in b for j in range(1, L - 1) if j in blk and j + 1 in blk))
            print('      L = 7: positions j with x_j, x_{j+1} mates occurring:', js, '| structures with no mate pair among j in {2,3,5} (the pairs the hand chain produces):', sum(1 for b in feas if not any(j in blk and j + 1 in blk for blk in b for j in (2, 3, 5))))
        print("      feasible:", feas)
