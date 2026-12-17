#!/usr/bin/env python3
"""Round 4: Lemma A against the club structures of round 3 (structure_bf.py, hand facts only).
Lemma A: pure twins of consecutive cycle vertices are adjacent; with all twins in one 3-part and each in a K3 full
component, adjacent twins are club-mates.  Count the feasible club structures that survive."""
from structure_bf import set_partitions, column_feasible
for L in (5, 7, 9, 11):
    feas = [b for b in set_partitions(list(range(1, L))) if all(column_feasible(L, k, b) for k in range(L))]
    surv = [b for b in feas if all(any(j in blk and j + 1 in blk for blk in b) for j in range(1, L - 1))]
    killed_by = [[j for j in range(1, L - 1) if not any(j in blk and j + 1 in blk for blk in b)] for b in feas]
    print('L=%d feasible without Lemma A: %s | consecutive pairs (j, j+1) that are NOT mates there: %s | surviving Lemma A: %d' % (L, feas, killed_by, len(surv)))
