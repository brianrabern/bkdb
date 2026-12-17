# Rotation Lemma (argued, 2026-12-11; needs a second reading)

Setting: G 9-critical, Δ = 9; P = (P1, P2, P3, j, v) a **minimum** (3,3,2)-partition in the sense of
Cranston–Rabern (arXiv 1305.3526) Definition 1 with r3 = 2 allowed: χ(G[P_i]) = r_i for i ≠ j, χ(G[P_j − v]) ≤ r_j;
minimum = lexicographically minimal (σ(P), d_{P_j}(v) − r_j), where σ counts edges inside parts with v removed
from P_j. Every partition reached by a move sequence is minimum (CR, proof of Lemma 4(2)).

**Lemma.** Let j = 1, let the active component X = {v, x, a1, a2} be a K4 component of G[P1], and suppose x ≠ v
has exactly two P3-neighbours, the two ends of a path component C = u1 … uL (L ≥ 2) of G[P3]. Then for every y ∈ C:

1. d_{P2}(y) ≥ 3;
2. d_{P1 − x}(y) ≥ 3; more precisely, d_{P1−v−x}(y) ≥ 3, or y is adjacent to all of v, a1, a2.

(The same holds with P1 and P2 exchanged.)

**Proof.** Fix y ∈ C. Since x ∈ X and X is a K4 component, d_{P1−v}(x) = 2. In P3 − y + x, the vertex x is
adjacent to the ends of C other than y, so C − y + x is a path; P3 − y + x is bipartite and has an edge, hence χ = 2.
Also d_{P3}(y) − d_{P3−y}(x) = 0 (y interior: 2 − 2; y an end: 1 − 1).

(1) Let P′ move x to P3 and y to P2, same j and v. If d_{P2}(y) ≤ 2 then G[P2 + y] is 3-colourable (colour y
last), so χ = 3, and P1 − x − v ⊆ P1 − v has χ ≤ 3; P′ is a (3,3,2)-partition. σ(P′) − σ(P) =
−d_{P1−v}(x) + d_{P2}(y) − d_{P3}(y) + d_{P3−y}(x) = d_{P2}(y) − 2 ≤ 0. If < 0, P is not minimum. If = 0,
d_{P1′}(v) = d_{P1}(v) − 1 = 2 (v loses x, gains nothing), so the tie-break value drops and P is not minimum.
Hence d_{P2}(y) ≥ 3.

(2) Let P′ move x to P3 and y to P1, same j and v. If d := d_{P1−v−x}(y) ≤ 2 then G[P1 − v − x + y] is
3-colourable, so P′ is a (3,3,2)-partition, and σ(P′) − σ(P) = −2 + d. If d ≤ 1, P is not minimum. If d = 2,
σ ties and d_{P1′}(v) = 3 − 1 + [v ~ y]: if v ≁ y the tie-break drops (contradiction); if v ~ y, P′ is also
minimum, so by CR Lemma 4(1) its active component (that of v in P1′) is a K4. v's neighbours in P1′ are
exactly a1, a2, y, so y ~ a1, a2. ∎

**Uses only** the definition of minimum partition and CR Lemma 4(1) (for the tie case of (2)). No Δ = 9 count is
used, so the must-fail test is moot for this lemma on its own: it constrains, it does not conclude.

**Engine.** `eng.py` flag `rot` (env `ROT=1` via `pc.run`): at every state with an `endf` entry (a, b, interior, K4),
for each listed K4 vertex w that is unmoved, has d_P3(w) = 2 with neighbours a and b, in a K4 that has a moved member
(so w ≠ v), every y in {a, b} ∪ interior gets d_other(y) ≥ 3 and d_own(y) − [y ~ w] ≥ 3. Weaker than the lemma
(only named club vertices; does not use the "adjacent to v, a1, a2" alternative), hence sound if the lemma is.

## Result (2026-12-11): rotation does not close path clubs

* **As a constraint.** v5 instance 19 (the C5 survivor), rerun with `ROT=1`: SAT after 675 s (baseline: SAT in
  79 s). Witness: `witnesses/rot_v5_19.json`. The constraint fires at the exhausting state (x's P3-neighbours are
  the club ends p1, z) and is met with unnamed neighbours: it only forces club vertices to degree ≥ 8. One SAT
  instance is enough to show the constraint cannot make every survivor UNSAT, so the full rerun was not done.
* **As a tie-break (STATUS §9, attack 1).** The proof shows the rotated partition P′ is strictly worse than P,
  except when d_{P1−v−x}(y) = 2 and y ~ v, a1, a2. So there is almost never an alternative minimum partition
  to rotate into, and a tie-break among minimum partitions cannot remove long odd cycles in general. The one
  exception is a club vertex joined to X − x. (Referee, 2026-12-16: on small dense critical graphs this tie case is the
  common one, so "rarely available" is not a consequence of the lemma; it did not occur in the survivors examined.)
