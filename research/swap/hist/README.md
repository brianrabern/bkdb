# hist.py: several moments of one named graph (2026-12-18)

The one-moment tools (`../twinall`) cannot close the path-club gap (`../twinall/EXIT.md`). `hist.py` checks short
**histories**: one named graph, several (3,3,2) partitions of it ("moments") linked by moves, every moment subject
to all the facts we have and to the exact exchange check (no admissible partition has a larger bipartite part).
Unnamed neighbours are counts per part and moment; between moments each may change part at most once.
UNSAT is sound for every pool size (no fact needs a neighbour to be named). Details in the file header.

## Validation

| Check | Result |
| --- | --- |
| `hist_selftest.py`: exchange finder with an arbitrary uncoloured vertex, random graphs on 8–9 vertices, all admissible partitions enumerated | 5,349 size-maximum partitions: 0 false reports. 46,431 one below the maximum: an exchange found in all |
| `scen.py TW SLOTS=1,2,3,4` (a pure twin at every slot of a C5, all part patterns) | INFEASIBLE in all 8, as in `../twinall/xch.py` |
| `scen.py TW SLOTS=1,2,3` | parts (0,0,0), (0,0,1), (0,1,1) INFEASIBLE; (0,1,0) consistent. So three consecutive pure twins in one 3-part are already impossible |

Two modelling errors were found and fixed while testing, both of which had produced false INFEASIBLE results that are
**not** reported here: the uncoloured vertex of an active K4 was allowed into P3 without counting its unnamed
P3-neighbours, and the active K4 was not forced to be a clique. Both were caught because a single moment came out
infeasible that had to be consistent. The nogood generalisation itself is argued in the file header and has no
independent test; treat every INFEASIBLE below as "computed, one implementation".

## Scenario H0: the simplest way an impure twin refills a 5-cycle's leftover

D = c0…c4 active, y = c2 leaves to the other 3-part, Z = c3 c4 c0 c1. x is a twin of y in the K3 component
X = {x, m, mp}, with one further P3-neighbour u, which lies in a K2 club {u, up}. Moments: **A** (y uncoloured on D),
**B** (triangle {w, u, up} active, u about to leave), **K** (same partition: u arrives at X, K4 {u, x, m, mp}; S3F fails,
so every unmoved member has at least 4 neighbours in the other 3-part), **C** (x has entered Z).

| Extra hypothesis | Result (M = 18–19, exchanges up to 2 out) |
| --- | --- |
| none (w from part 1, mates unmoved) | **consistent** (391 s); also consistent with w from part 0, there also with one or both mates already moved (about 350 s each) |
| + a second waiting twin x2 of y whose extra is up, so that both exits of the triangle release a twin (x2 in part 0) | **consistent** (542 s) |
| a mate adjacent to both ends c1, c3 of Z | INFEASIBLE at once, twice over: moments A, K with 6a and the catalogue (Lemma Q), and moments A, K, C with 6a alone (Lemma Q′) |
| both mates adjacent to both w and up | INFEASIBLE at once (6a at B makes w adjacent to x, but x has only c1, c3 in P3 at K) |

So this history is not excluded by itself. What the rules can add is *forcedness*: x enters Z only if no unmoved
member of the K4 has a better move. The two infeasible rows say a mate cannot be bound to Z, and at most one mate
can be bound to the leftover edge {w, up}; so in a forced refill at least one mate is bound to **another** leftover,
whose own history then has to be brought in. That is where the check stops being local.

## Lemma Q (argued; the reducibility step is a catalogue lookup)

Let X = {x, m, m′} be a K3 full component of a 3-part, D the active odd cycle with |D| ≥ 5, z, y, z′ consecutive on D,
x adjacent to z, y, z′. If a mate of x is adjacent to both z and z′, then no vertex u that is non-adjacent to
z, y, z′ is joined to X.

*Proof.* z has two neighbours in X, so it is joined to X (6a); likewise z′. If y has two neighbours in X it is joined
too. Suppose u is joined to X and u ≁ z, y, z′. The graph induced on {x, m, m′, z, y, z′, u} is then one of two graphs
(y adjacent to x only, or y joined to X), with z ≁ z′. Both are in the d1-AT catalogue
(`data/catalogue/d1AT_minimal_6to9.g6`, checked with `research/pathclub/cat.py`). ∎

**Lemma Q′ (argued; no catalogue).** Same setting, and suppose x later enters Z = D − y from the K4 {v, x, m, m′}, v
being the arrival. If a mate of x is adjacent to both z and z′, then v ~ z and v ~ z′.

*Proof.* As above both mates are adjacent to z and z′. After x has entered, z lies on the active cycle and
{v, m, m′} is a K3 full component of x's old part; z has two neighbours in it, so it is joined to it (6a). ∎

So a mate cannot be bound to Z when the arrival comes out of P3 (it was then in another component of P3 than z),
and when the arrival comes from the other 3-part it must be adjacent to both ends.

Consequences. (i) An extra of x (a vertex of P3 off D) can never arrive at X while a mate is adjacent to both ends.
(ii) More generally this is a version of fork A's T2 that does not need x to be pure.

## What this run decides

It does not close the gap, and it does not exhaust the method: the basic history is consistent, but every way of
making it *forced* that could be named locally is infeasible. The remaining branch (a mate bound to another
leftover) needs that leftover's history as part of the scenario. Scenarios take seconds to minutes, so a tree
of such branches is affordable; whether the tree is finite is the open question.

## Files

`hist.py` (engine), `scen.py` (scenarios H0, TW), `hist_selftest.py`, `hshow.py` (print a candidate), `logs/`.
`HIST_OFF=cat,S,5a,6a,F6,xA,…` switches fact groups off, to see which ones a result needs.

## Later the same day: canonical exit

`CANONICAL.md`: the forced-refill scenarios one level down (W, with and without the twin structure) and the static
picture of an exhausted 5-cycle are all consistent; a new exit rule (the vertex next to the latest entrant leaves)
makes every refill a named neighbour of the previous entrant and the exhausting entrant a mate of the first one;
and the chain of immediate swaps is impossible (Proposition C, hand proof by Lemma S, computed with `scen.py PURE4`).
New scenarios in `scen.py`: `W` (`TWN=1`), `CAN`, `PURE4` (`ONLY=`, `S3F=`), `EXH` via `exh1.py`. New switch:
`HIST_CONSEC=1` (no unnamed vertex moves between moments).
