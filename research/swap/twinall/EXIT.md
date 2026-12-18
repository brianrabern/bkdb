# Can an exit rule keep twins of long leftovers from ever being released? (2026-12-17, evening) — no, not statically

Setting: size-first partition, `ADJACENT.md`. Theorem P gives every fresh long cycle an exit vertex with no pure twin.
A twin with further P3-neighbours ("extras") can refill only after its extras have left P3, and each of them leaves as
the chosen exit vertex of some active cycle. So one could hope for a rule: *never let a vertex leave if that releases
a twin of a long leftover*. That needs, at every active cycle, an unmoved vertex that is neither

* **t**: a vertex with a pure twin (only matters on a long cycle), nor
* **w**: the last extra of a waiting twin x of some long leftover Z (x is an unmoved K3-club vertex, adjacent to the
  vertex y that left Z's cycle, with P3-neighbours exactly this vertex and the two ends of Z).

Whether such a vertex always exists is a question about one moment, so `xch.py` can test it (`SCEN=`; the leftover
is a named P4, exchanges of up to two vertices are checked exactly, UNSAT is sound for every pool size M).

| Active cycle | Unmoved vertices are | Result |
| --- | --- | --- |
| triangle (K2 club + entrant) | w, w (same leftover) | **consistent** (M = 12; no exchange up to size 3). In the witness the two waiting twins are club-mates |
| C5 | w, w, w, w (same leftover) | INFEASIBLE (M = 18, 8 rounds) |
| C5 | t, w, w, w | **consistent** (M = 18; no exchange up to size 3) |
| C5 | w, t, w, w | **consistent** (M = 18) |

So the rule cannot be justified by a one-moment argument: at a triangle both exits can release a twin, and on a
5-cycle mixed patterns survive. (Consistent means: not excluded by the facts encoded plus all exact exchanges on
the named vertices. Larger pools or more facts could still exclude them.)

Also tested: the picture just after a **non-twin refill** of a long leftover whose two witnesses are the two
entrants of a twice-entered K2 club (`SCEN=0:n0`, `SX=K2`: a K3-club vertex y adjacent to the two cycle neighbours of
the entrant, not to the entrant, and to both vertices of a K2 component). **Consistent** at M = 14 and M = 20.
So "the first refill of a long leftover is a twin move" does not follow from a one-moment argument either.

Conclusion (computed, negative): with the facts we have, no argument that looks at a single partition can close
the path-club gap. What is left necessarily links several partitions through the moves between them, as the
November finite check for triangle clubs did.
