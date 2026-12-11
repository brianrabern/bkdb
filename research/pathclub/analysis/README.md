# Path-club witness analysis (2026-12-11)

Scripts read the stored SAT witnesses (`../*sat_*.json`; each names the roles of a local history, their edges,
and the part of each role at each state). Run from `research/pathclub`.

## Cycle Pairing Lemma: dead as a route (claim `trap-cycle-pairing`)

Target (STATUS.md §9, attack 2): at the exhausting send, X's three unmoved members see the same four
consecutive club vertices, giving an induced K3 ∨ P4 (impossible, CR Lemma 3.10).

`refill.py` over all 393 witnesses (refsat, v2–v6), output `refill.out`, columns
(run, |X − x| at the final send, how many of them have moved, |common club neighbours|):

* The hypothesis never holds. From v3 on, in every witness all three other members of X are *arrivals*;
  x is X's last original vertex. (refsat and v2 have 24 witnesses each with one original left.)
* Even dropping "unmoved", the three share at most 2 club vertices (one v5 witness), usually 0 or 1. Never 4.

So the lemma cannot be derived from the constraints the engine encodes. (It is not shown false for real
graphs: a witness is a local history, not a graph.)

## Why the CR mechanism cannot close path clubs

Every survivor is the extremal configuration of CR Lemma 9: X is activated three times, each activation is an
arrival, and the three departures (p1, the mid send, x) are X's three original vertices. For a 3-part or K2
partner, CR's Claim 5 closes this case by showing the active K4 is *joined* to the partner club (K4 + K2 = K6).
For a path club this is impossible by degree: a vertex of the active K4 has d_{P3} ≤ r3 + 1 = 3 (Lemma 4′(5)),
while a path club on L ≥ 4 vertices would need L neighbours. So no Lemma 6/9 transfer of the joinedness kind
exists for path clubs. A proof must get its contradiction another way: a d1-choosable induced configuration
other than K3 ∨ P4, a recolouring, or a change of strategy that keeps long odd cycles from becoming active
(rotation, attack 1).
