# Static closure around an active long odd cycle (started 2026-12-16)

**Question.** In a minimum (3,3,2)-partition of a 9-critical graph with Δ = 9 and ω ≤ 5, can the active component be
an odd cycle of length ≥ 5 at all? If not, "every P3 active component is a triangle" holds for free and the
conditional K6 result (M2a) becomes K6 (M2). This is attack 1 of docs/STATUS.md §9 ("avoid them") in its strongest form.

**Why a new engine.** `research/pathclub` models *move histories* under the Cranston–Rabern rules; its survivors escape
through unnamed vertices that change part during gaps. Here there is no history. The only inputs are facts that hold in
*every* minimum partition, and every partition reached by a move (an active vertex u with d_{P_i}(u) = r_i goes to P_i)
is again minimum, with no "moves once" or "not joined" rule. So the facts hold in every state of the move tree, and
vertices outside the named pool never change part.

## Facts encoded (all for a minimum partition; A = active component in part j)

| | Fact | Source |
| --- | --- | --- |
| F1 | A is a K4 (3-part) or an odd cycle (P3), a full component of G[P_j]; every vertex of A has degree r_j in A | CR Lemma 4(1), proof valid for r = 2 |
| F3 | every a ∈ A has d_{P_i}(a) ≥ r_i for i ≠ j; all degrees are 8 or 9 | else G is 8-colourable; criticality |
| F4 | if a ∈ A has d_{P_i}(a) = r_i, moving a to P_i gives a minimum partition (so F1–F6 hold there) | CR Lemma 4(2) |
| F5′ | Lemma 6(a): a ∈ A with ≥ 2 neighbours in a full K3 component S of a 3-part is joined to S (`l6a`, and S = previous K4 minus the mover) | CR Lemma 5(a) + d ≤ 4 |
| F6 | for every y ≠ v (v the active vertex) in part a and every b ≠ a: d_{P_b − v}(y) ≥ r_b or d_{P_b − v}(y) ≥ d_{P_a − v}(y) | new, one line: otherwise moving y to P_b is valid and lowers σ |
| R | no K6; no induced d1-AT graph from data/catalogue/d1AT_minimal_6to9.g6 (lazy, `cegar.py` / `lazy.py`) | ω ≤ 5; reducibility |

Not encoded: Lemma 5(a) in full (three neighbours in one 3-chromatic component when d = 4), colourability of the parts
beyond what F1 gives, and swaps of two or more vertices. Leaving facts out keeps UNSAT sound and makes SAT weaker.

## Files

* `static.py`: CP-SAT model. Pool of M vertex slots, adjacency among them, base part of each, and per slot the number of
  neighbours outside the pool in each part. Cycle = slots 0..4; WLOG c0 has exactly three P1-neighbours, slots 5,6,7.
  Eager tree: all 10 level-1 states; `all2` adds every level-2 state; LEVEL=3 adds level 3 below (c0 → P1).
  Pool discipline for a sound UNSAT at any M: a slot is used only if it is a named member of a modelled state, and a
  modelled state may have unnamed members only if the pool is full (the pool is a BFS prefix of the closure).
* `cegar.py`: static.py + lazy nogoods for K6 and catalogue graphs.
* `sim.py`: independent concrete check of a witness: walks every move to depth D and tests F1, F3, F6.
* `lazy.py`: solve → `sim.walk` → add the violated or not-fully-named states (fixed slots, naming required) → repeat.
  Ends with a witness that is *closed to depth D*: every state within D moves is fully named and satisfies F1, F3, F6.
  (With naming required an UNSAT from lazy.py is not a proof unless M is large enough; a CLOSED witness is always valid.)
* `show.py`: print a witness; K6 and K3 ∨ P4 checks.

## Results so far (2026-12-16; CP-SAT, 2 cores, one implementation; SAT witnesses checked by sim.py)

| Run | Result |
| --- | --- |
| `static.py M=32 LEVEL=2` + catalogue (`cegar.py`) | SAT, clean witness after 4 rounds |
| `cegar.py M=28 LEVEL=3 OPTS=l6a,all2` | SAT, clean witness after 2 rounds, but the pool is full (28 of 28) and sim.py finds violations on branches that were not modelled. Inconclusive |
| `lazy.py M=36 D=2 NOCAT=1` | CLOSED to depth 2 on 13 vertices: C5 with c0,c1 joined to T0 and c1..c4 joined to a P2-triangle that is joined to T0. Contains K7 and K3 ∨ P4, so it is not a model once ω ≤ 5 and reducibility are imposed |
| `lazy.py M=36 D=2` (with K6 and catalogue) | not converged after 13 rounds (16 min): every round is SAT, and each witness still has a few violating paths or about 40 labelled reducible sets. Inconclusive |

**Reading.** Without ω ≤ 5 the closure has a small closed model (it is the "everything joined" structure, as in K9).
The live question is whether a closed model survives K6-freeness and reducibility as the depth grows.
A homogeneous closed model is impossible by counting (if every vertex were a hole of both other parts' lines,
|P1| = |P2| = 3n/4), so any model must be inhomogeneous or grow with depth. The runs here are too small to decide.

## To run on a bigger machine

    pip install ortools pynauty networkx
    python3 lazy.py M=60 D=3 ROUNDS=500 TL=1200 STATE=lz60.json OUT=closed60.json     # resumable via STATE
    python3 sim.py closed60.json D=6

A CLOSED witness for D = 3, 4, ... with K6 and catalogue on is evidence that the facts above cannot exclude long active
cycles. Steady non-convergence is weak evidence the other way; then encode levels symbolically (static.py) with a large
pool and aim for UNSAT, which would be a proof modulo F1–F6 and the code.
