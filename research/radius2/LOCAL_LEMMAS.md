# Local lemmas for 9-mules with K5-block structure (omega <= 5, <= 3 nbrs per foreign block, all vertices degree 9)

All "reducible" verdicts are Alon–Tarsi certificates for d1-choosability (sound). "Not reducible" means
"no Alon–Tarsi certificate" (a choosable-but-not-AT configuration could still exist).

## Two-Block Lemma (exhaustive over all K5+K5 cross patterns, up to isomorphism)
edges between two blocks | reducible patterns
  <= 5                   | 0
  6                      | 43 / 55
  7                      | 92 / 95
  8..15                  | all 832
=> in a 9-mule any two blocks are joined by at most 7 edges; 67 two-block patterns (<= 7 edges) survive.

## Pair-Plus-One Lemma (exhaustive: 67 surviving pairs x every labelled attachment of one outside vertex w,
## w with a <= 3 nbrs in A, b <= 3 in B, s = a + b <= 5)
entry = reducible / total
            s=1     s=2     s=3        s=4        s=5
  e_AB=0    0/10    0/45    0/120      0/200      0/200
  e_AB=1    0/10    0/45    0/120      0/200      0/200
  e_AB=2    0/30    0/135   0/360      0/600      0/600
  e_AB=3    0/60    0/270   0/720      18/1200    1002/1200
  e_AB=4    0/140   0/630   0/1680     2554/2800  2776/2800
  e_AB=5    0/280   0/1260  2970/3360  5590/5600  5600/5600
  e_AB=6    0/110   0/495   1252/1320  2198/2200  2196/2198
  e_AB=7    0/30    0/135   360/360    600/600    596/598
Reading: reducibility switches on at e_AB + s ~ 8; never below e_AB + s = 7.
Always reducible: (e_AB=5, s=5), (e_AB=7, s=3), (e_AB=7, s=4).

## Three blocks (sampling, pairs individually non-reducible): survival vs total edges among the 3 blocks
  9: 43%   10: ~15%   11: ~3%   >= 12: 0 / 140
Minimal killers: 651 isomorphism classes from 732 kills (no short catalogue), but nearly all have block split
(1, a, b): one outside vertex attached to a block pair -> organised exactly by the Pair-Plus-One table above.

## Testing the pure combinatorial statement (orbit_pp.py, class 2 x Z4, 8 blocks)
Hard constraints: 9-regular, omega<=5, <=3 per foreign block, <=7 edges per block pair, and
e_AB + s_w <= T for every block pair (A,B) and every vertex w outside them.
- T = 99 (pair cap only, control): transversal-free blowup found after 198 iterations.
- T = 8: transversal-free blowup FOUND (pp_k5_D5_c2_r4_T8.g6) -> the numeric condition at 8 does not force
  transversals. It is still reducible (8 reducible closed neighbourhoods; radius-2 hit), consistent with the table:
  cells with e_AB+s = 8 are mostly reducible.
- T = 7: 80+ iterations, every candidate has a transversal; solver slowing (~27 s/solve). Undecided.
  State: pp7_k5_D5_c2_r4_P3_C1_R99.json.gz ; resume with
    SYM=1 KRIM=99 PPT=7 python3 orbit_pp.py 5 5 2 4 <seconds> 3 1

## T = 7 run (follow-up)
- CEGAR with 300 transversal blocks per solve (CaDiCaL and Glucose raced): every candidate had a transversal,
  but single solves grew past 6 minutes. Latest state: pp7_state_latest.json.gz (11,183 clauses; rename to
  ppG7_k5_D5_c2_r4_P3_C1_R99.json and run orbit_ppG.py, or to pp7_... and run orbit_pp.py).
- Enumeration of base models (enum_pp.py) is NOT informative: calibration found 0 transversal-free graphs among
  15,439 base models even with no cap (T=99), so transversal-free graphs are too rare to sample.
- No QBF solver available here. The problem is natively 2-QBF (exists graph, forall transversal: an edge inside);
  CAQE / DepQBF / QFUN on the same encoding is the natural next tool.
Status: T = 7 undecided.

## T = 7 as a 2-QBF (qbf_pp.py -> pp7_T7.qdimacs.gz)
exists (edge-orbit vars + base-constraint aux + 11,183 learned clauses)  forall (40 vars: one per block-value)
exists (Tseitin)  :  Y misses a block  OR  Y has two vertices of a block  OR  Y spans a cross edge.
omega <= 5 is deliberately omitted (a relaxation: UNSAT still proves the claim; a SAT witness must be checked for K6).
Validated against CEGAR ground truth on 3 small cases (1 SAT, 2 UNSAT): all agree.
DepQBF (built from source) ran 33 min on the T=7 instance without a verdict; CEGAR (Glucose) reached 13,464
clauses with candidate graphs down to ~177 transversals each, then single solves exceeded 18 min.
Recommended: expansion/CEGAR-style QBF solvers (CAQE, RAReQS, QFUN) on pp7_T7.qdimacs, or resume
  SYM=1 KRIM=99 PPT=7 MULTI=300 python3 orbit_ppG.py 5 5 2 4 <seconds> 3 1   (state: pp7_state_latest.json.gz,
  rename to ppG7_k5_D5_c2_r4_P3_C1_R99.json)
for many hours.
