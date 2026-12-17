#!/usr/bin/env python3
"""Round 3: independent check of the two computed claims of twinall/README.md for L = 5, from the hand facts only
(Structure Lemma facts: all twins in P_b, every c_k has exactly 4 P_b-neighbours, 6(a), 5(a)).
For every club structure on the twins and every adjacency of the club extras to the cycle (enumerated per column):
  no23: is there a completion in which x2, x3 are not mates?
  nb  : is there a completion in which every twin has a mate that is NOT a blocker for its slot
        (blocker for slot i: neighbours on Z = D - c_i neither empty nor exactly {c_{i-1}, c_{i+1}})?"""
import itertools
from structure_bf import set_partitions
L = 5
def run():
    n_struct = n_compl = nb_ok = no23_ok = 0
    for blocks in set_partitions(list(range(1, L))):
        # vertices of the twin clubs: twins and extras
        extras = []; club_of = {}
        for bi, b in enumerate(blocks):
            for i in b: club_of[('x', i)] = bi
            for e in range(3 - len(b)): extras.append(('e', bi, e)); club_of[('e', bi, e)] = bi
        members = {bi: [u for u in club_of if club_of[u] == bi] for bi in range(len(blocks))}
        cols = []
        for k in range(L):
            twins_here = [('x', i) for i in ((k - 1) % L, k, (k + 1) % L) if 1 <= i <= L - 1]; opts = []
            for sub in itertools.chain.from_iterable(itertools.combinations(extras, q) for q in range(len(extras) + 1)):
                A = set(twins_here) | set(sub); n = 4 - len(A)
                if n < 0: continue
                ok = True; whole = False
                for bi, mem in members.items():
                    c = sum(1 for u in mem if u in A)
                    if c >= 2 and c < 3: ok = False
                    if c == 3: whole = True
                if ok and (whole or n >= 3): opts.append(frozenset(sub))
            cols.append(opts)
        if any(not o for o in cols): continue
        n_struct += 1
        for choice in itertools.product(*cols):
            n_compl += 1
            adj = {u: set() for u in club_of}                      # cycle neighbours of each club vertex
            for i in range(1, L): adj[('x', i)] = {(i - 1) % L, i, (i + 1) % L}
            for k, sub in enumerate(choice):
                for u in sub: adj[u].add(k)
            def nonblocker(u, i):
                onZ = adj[u] - {i}; return not onZ or onZ == {(i - 1) % L, (i + 1) % L}
            if all(any(nonblocker(u, i) for u in members[club_of[('x', i)]] if u != ('x', i)) for i in range(1, L)): nb_ok += 1
            if club_of[('x', 2)] != club_of[('x', 3)]: no23_ok += 1
    print('L = 5: feasible club structures %d, completions (extras adjacency) %d' % (n_struct, n_compl))
    print('  completions with x2, x3 not mates (hypothesis no23): %d   -> %s' % (no23_ok, 'INFEASIBLE, agrees with twinall' if no23_ok == 0 else 'FEASIBLE, disagrees'))
    print('  completions where every twin has a non-blocker mate (hypothesis nb): %d   -> %s' % (nb_ok, 'INFEASIBLE, agrees with twinall' if nb_ok == 0 else 'FEASIBLE, disagrees'))
run()
