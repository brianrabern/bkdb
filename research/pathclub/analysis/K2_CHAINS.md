# Path clubs as chains of K2 clubs: no handle (argued, 2026-12-16)

Idea (docs/STATUS.md, untried ideas): split a path club q1 … q2k (k ≥ 2) into the edges q1q2, q3q4, … and apply the
K2-club machinery (docs/archive/K2_CLUB_LEMMA9P.md) edge by edge.

It cannot start. Every step of that machinery (Lemma 6-S(a),(b), ping-pong, the feeder split) needs a vertex u of the
active K4 adjacent to **both** vertices of the K2 club, and uses that the K2 club is a full component of G[P3]
(in 6-S(b): "b, now an isolated vertex").

* Under S3F the Pairing Lemma gives every unmoved w of a K4 that sends into P3 exactly two P3-neighbours, and w could
  itself move into P3. By Lemma 4′(2) its new component is an odd cycle, so the two neighbours are the two **ends** of
  a path component. For a path club on ≥ 4 vertices the ends are not adjacent, so no such w is adjacent to both ends
  of any edge of the club.
* An edge q_{2i−1}q_{2i} of the path is not a component of G[P3], so the "isolated vertex" step of 6-S(b) fails too.

So the K2 lemmas have no instance on a path club. With `trap-cycle-pairing` and `trap-rotation` this closes the three
cheap attacks of STATUS §9.
