# Radius-2 barrier lemma: computer-proof run for the symmetric class 2 x Z_3 (6 blocks)

Claim being proved (for this class): every 9-regular K5-blowup on 6 blocks with a rotation of order 3 acting on
two classes of 3 blocks, omega <= 5, <= 3 neighbours per foreign block, and NO independent transversal,
contains an Alon–Tarsi d1-reducible induced configuration spanning <= 3 blocks (hence cannot be a 9-mule).

Proof = the CEGAR below terminating with UNSAT.

Constraints (all proved or definitional)
- class definition (degree, omega, per-block cap)
- Two-Block Lemma: <= 7 edges between any two blocks (all 832 K5+K5 patterns with >= 8 cross edges are reducible)
- kill clauses: forbid the exact induced cross-pattern of a reducible configuration (+ its 240 images under
  uniform value permutations of one class: same abstract pattern, so equally reducible)
- symmetry breaking: lex order of value rows in class 0 (a genuine symmetry)
- NO empirical constraints (rim cap disabled: KRIM=99)

Build & run
  gcc -O2 -o killer_small killer_small.c          # Alon–Tarsi radius-2 killer (smallest-first, minimised)
  gcc -O2 -o mulefilter mulefilter.c
  gunzip proofsym_k5_D5_c2_r3_P3_C1_R99_PC7.json.gz
  SYM=1 KRIM=99 PAIRCAP=7 python3 orbit14.py 5 5 2 3 <seconds> 3 1
  (python deps: python-sat, networkx; resumes from the json state automatically)

Output to watch
  "killed #k ..."          a transversal-free candidate was killed (pattern clause added)
  "*** SURVIVOR ..."       transversal-free with no AT-reducible <=3-block configuration: check by hand!
  "candidate parked"       killer timed out: candidate appended to pending_*.g6 for exhaustive re-check
  "...: UNSAT"             DONE: the claim holds for this class

Progress at hand-off: ~170 kill patterns (x240 images), kills per 100s chunk 44,32,28,24,22,20, zero survivors.
Rough estimate: 20-40 more chunks of 100s (i.e. under an hour of uninterrupted runtime).

Caveat: "SURVIVOR" means no ALON–TARSI reducible configuration; a survivor must still be checked for
choosable-but-not-AT configurations (exactchoose.c) before being called a counterexample.
