# Independent re-implementation of the K2-club computation (K2X.md), 19 December 2026

Author: an agent that read only `/home/claude/a2/spec` and wrote everything in `/home/claude/a2/work`.
Nothing here has been read by a person. "Refuted" means: my constraint model of the case has no solution
(CP-SAT `INFEASIBLE`). It is not a proof.

**Re-run everything:** `cd /home/claude/a2/work && python3 -W ignore run_stages.py` (about 9 minutes on 2 cores;
writes `results.json`, `results_table.md`). Fact test: `python3 static_test.py 11 400`.

## Summary

| | pattern I | pattern II | pattern III | all |
|---|---|---|---|---|
| K2X.md §1 | 36 | 73 | 80 | 189 |
| mine, g1/g2 not told apart when j = 1 (convention B) | 36 | 73 | **82** | 191 |
| mine, g1 := the arrival at m1 (convention A, the list I ran) | 36 | 73 | 97 | 206 |
| refuted, stage 2 (facts only) | 30 | 65 | 96 | 191 |
| refuted, stage 3a (+ departed originals, + later club members named) | +4 | +6 | +1 | 202 |
| refuted, stage 3b (+ virtual moves; the exchange fact was on too, no case needs it) | +2 | +2 | — | **206** |
| not refuted | 0 | 0 | 0 | 0 |

* Patterns I and II: my count agrees with K2X.md. Pattern III: it does not (82 or 97 against 80); see (a).
* Every case of my (larger) list is refuted by my model, so the disagreement in III does not leave an open case
  **in my model**. The 15 cases my stage 2 leaves open are 14 of the 20 that K2X.md §4 lists after its first pass
  plus one more (I, j = 2, exits 1,1, no coincidence); the six cases of that list that my stage 2 already
  refutes are exactly the six that K2X.md §8 says fell to tie closure and to the facts (b), (c) (C1 is in my
  stage 2; so is Lemma λ, but no stage-2 refutation needs it, see (c)). The two implementations were written without sight of each other, so this agreement
  is evidence for both, not a check of either.
* A by-product, found by ablating the solver and then written out by hand (appendix A): **a club cannot send
  twice into the same K2 leftover with the exit in between returning to it** (K2X cases "I, arrivals a
  (ping-pong)", i.e. I 4 and I 5 there; and "III, arrival b"). The argument is ten lines, uses no exchange and no
  minimality beyond Lemma 4(2), C1 and Pairing, and does not need the third entry in pattern I.
  K2X.md has I 4 only as "refuted by virtual moves alone, 19 rounds". Appendix A′ does the same for
  pattern II with b = w1.
* What the refutations need (ablations in (c)): Lemma λ, the exchange fact and the exclusion constraints are not
  needed by any case. C1, Lemma 6(a), Lemma 4(2), S3F/Pairing and K6-freeness carry stage 2; departed originals
  and the naming of the clubs that a and b join carry stage 3a; departed originals plus virtual moves carry 3b.
* The most important doubts are in (d): the III count; `F6` and several other named facts are used but not
  defined in the documents I was given; the catalogue's use is not specified (I did not use it); the Lean files
  say themselves that they must not be cited as checked.

## (a) Stage 1: the case list

`stage1_enum.py`, counts in `stage1_counts.txt` (written before comparing; I had already read K2X.md, numbers
included, as the brief required, so the derivation is independent but not blind).

**Derivation.** Z = {a, b}. X ⊂ P_0 is the club of e1; all entrants from one 3-part are K4-mates (Mates), so at
most one club Y ⊂ P_1 sends an entrant. Origins 000 are excluded by the corollary of LEMMA9_AUDIT.md §3. So one
club R sends two entrants (moments m1 < m2), the other club S one: patterns I (R R S), II (R S R), III (S R R).
The list of coincidences is not typed in: the program enumerates abstract histories of *listed events*: an
activation of X or Y by an arrival (the vertex the previous listed event sent there, or an anonymous vertex), after
which the K4 sends an unmoved member into Z, to the other listed club, or away; after an entry the triangle
sends its unmoved vertex (first a, then b) to X, to Y, or away to part 0 or 1. Rules, all about the order of
events only: a vertex moves once; arrivals stay; the k-th activation of a club has k moved members, and a fourth
activation before the third entry would be an earlier bad event; D4 (a club that sent e1 and e2 is never active
again); the history stops at the third entry. 4,239 histories. From each one the program reads the pattern, j
(activations of R after m1, up to and including m2; j ≤ 2 comes out by itself), the roles R at m1 = {e, e′, g1, g2},
R at m2 = {e′, g1, g2, w1} or {e′, g1, w1, w2}, S = {e″, s1, s2, s3} (unordered), the exits, and which roles are
the same vertex. A case is (pattern, j, exit of a, exit of b, set of coincidences).

**What can coincide** (this is what the enumeration finds; I also derived it by hand first):
* a = w1 (patterns I, II; in II only for j = 2, because for j = 1 the K4 that a joins would send e3 before e2
  has entered); a ∈ S (I, II); a = g1 or, for j = 1, a = g2 (III).
* b ∈ S (I); b = w1, or b = w2 for j = 2 (II); b = w1 (III). b ∉ R in I (D4).
* g2 ∈ S for j = 2 (I; II when the activation in between comes before the second entry).
* a member of S that is unmoved at S's moment and later joins R: as w1, w2 (II), as g1, g2 (j = 1), w1, w2 (III);
  at most two of them, because S has a moved member at its moment and at most three activations.
* Order constraints between these (II, j = 2: a = w1, g2 ∈ S, b = w2 put the activation in between before the
  second entry; s = w1, b = w1 put it after; III: a = g1 excludes an S-member as g2).
* Nothing else: entrants, a, b cannot be other roles (parts and times do not fit); 3 members of S cannot all move.

**Counts.** I 36 (j = 1: 12, j = 2: 24), II 73 (15, 58): equal to K2X.md. III: 97 (51, 46) if g1 is by definition
the arrival that makes R active at m1 (the text says so for j = 2 only); 82 (36, 46) if for j = 1 the two members
g1, g2 are not told apart. K2X.md has 80.

**The disagreement (III).** I cannot see the other list, so I can only delimit it.
* The positions of the three III cases K2X.md names (III 0 = exits 0,0 nothing coincides; III 7 = exits 0,1 with
  b the arrival; III 15 = exits 1,0 nothing coincides; all j = 1) fit block sizes of convention B (5, 8, 9 cases
  for exits 00, 01, 10) and do not fit convention A (7, 11, 13). So K2X.md very probably uses convention B and
  has **two cases fewer than my 82**.
* Convention B, III, per (j, exit a, exit b): (1,0,0) 5; (1,0,1) 8; (1,1,0) 9; (1,1,1) 14; (2,0,0) 7; (2,0,1) 11;
  (2,1,0) 11; (2,1,1) 17. The full lists are in `cases_symmetric.json`.
* Three of the 82 contain a K6 among the listed K4s and triangles alone: {g1, g2} both from S with b = w1
  (exits 0,1 and 1,1), and g ∈ S, g′ = a, b = w1 (exits 1,1). If the other program drops two of these, or drops the
  two cases in which a and b both return to R and a member of S also joins R (j = 1 and j = 2, exits 1,1), the
  total is 80 and the three quoted positions still fit. Both are guesses. In each of these candidate cases the
  order of events is possible. Example (j = 1, exits 1,1, g = S-member, g′ = a, w1 = b): S sends e1; a joins R,
  which sends an original o; S is active again and sends s to R; R = {e2, e3, a, s} sends e2; b joins R;
  R = {e3, a, s, b} sends e3. So if they are missing from the other list they are missing cases, though harmless
  ones if they are the K6 ones. (The block argument assumes the other list is ordered by j, exit of a, exit of b,
  which is what the quoted indices of patterns I and II fit.)
* **All 97 cases of convention A, which cover the 82, are refuted by my model, 96 of them at stage 2.**

## (b) The model (`model.py`)

**Vertices.** The roles (merged as the case says); optional *pool* vertices, distinct from the roles and from each
other, each with a stated purpose; everything else is unnamed.

**Times.** Eight placements: t0 = K1 (sending K4 of e1), t1 = T1 (triangle e1 a b), t2 = KA (a has joined its K4),
t3 = K2, t4 = T2, t5 = KB, t6 = K3, t7 = T3. Epochs {t0,t1,t2}, {t3,t4,t5}, {t6,t7}: inside an epoch the partitions
are consecutive, so only e_i, a, b change part. A named vertex other than these has one part per epoch, at most
one change in all, and a flag "moved before t0". KA = K2 or KB = K3 when the case says that a (b) is the arrival
of the next sending K4 (a Boolean when a or b is a member of S and S sends next); then nothing moves in the gap.

**Unnamed neighbours (soundness).** For each named v and each of the 15 "trajectories" (p1, p2, p3) with at most
one change, an integer ≥ 0 counts the unnamed neighbours of v with those parts in the three epochs. A real
vertex moves at most once and, if unnamed, not inside an epoch, so every real configuration gives such counts.
Nothing else is assumed about unnamed vertices; in particular statements about components are imposed only where
all vertices involved are named, or as equalities of counts that hold whoever the unnamed vertices are.
A pool vertex may be absent. A constraint "all neighbours of v in part p at time t are named" is used only where I
can bound the number of real non-role vertices it concerns by the size of the pool group (given with each).

**Constraints.** d_p(v, t) = neighbours of v placed in part p at t. "View": any vertex of the active component
may be taken as the uncoloured vertex (the exchange inside a K4 or a triangle changes neither sizes nor σ).

| tag | constraint | source |
|---|---|---|
| once | every vertex changes part at most once; moved vertices stay | rule of the sequence |
| roles | parts and "moved" flags of the roles at the listed moments, as in (a) | K2X §1; D4 for pattern I |
| start | each sending K4 has a moved member; the arrival named by the case is moved | LEMMA9_AUDIT §4 |
| A | a sending K4 is a clique; each member has exactly 3 neighbours in its part; 3–4 in the other 3-part, 2–3 in P3 | Lemma 4(1); colouring (`extend_le_two/one`); 4(5) |
| S3F | unmoved member of a sending K4: 4 in the other 3-part, 2 in P3 | S3F fails; Pairing (K2_CLUB §3.4) |
| B | triangle: clique, each vertex has exactly 2 in P3, 3–4 in each 3-part; a (b) has exactly 3 in the part it moves to | Lemma 4(1) r = 2; colouring; 4(5); definition of a move |
| C | Z's component is a K2 at t0 ({a,b}), t2,t3 ({e1,b}), t5,t6 ({e1,e2}) | K2X §1 |
| 4(2) | view u with exactly 3 neighbours in the other 3-part: they are pairwise adjacent, each has exactly 2 neighbours in that part, a named vertex of the part adjacent to one of them is one of them, same unnamed count | Lemma 4(2) |
| 4(2)′ | view u in a 3-part with exactly 2 neighbours in P3: each has exactly one P3-neighbour | Lemma 4(2), r = 2; `nbr_le_one_b` |
| 6a | view u, x a named neighbour of u in a 3-part q (not u's), y in x's clique component: u ≁ y ⇒ d_q(u) = 4; u ~ x, y ⇒ u adjacent to every named vertex of that component, and to its unnamed vertex if there is one | Lemma 6(a) (`Lemma6a.lean`), with d_q(u) ≤ 4 |
| KA, KB | the K4 that a (b) joins: its members are the neighbours of a (b) in its new part at t2 (t5); A, 4(2), 6a for every member as a view; it has an unmoved member besides a (b); **all three members named** (pool group A, 6 vertices: at most 3 + 3 non-roles) | Lemma 4; "no fourth activation before the third entry" |
| clubs | a role or pool vertex placed in a 3-part has exactly 2 neighbours there (3 in the active K4); its neighbours in the part are pairwise adjacent and their neighbours in the part are its own; adjacent vertices in one part have equal unnamed counts there | a vertex that is, was or will be in an active K4 lies in a K3 full component (K2X §2; K2_CLUB Thm 5.1(3)) |
| J | a role or pool vertex placed in P3 has 1 or 2 neighbours there; no named triangle in P3 except the active one | components of P3 that are entered or left are paths (SIZE_FIRST C3); P3 minus the uncoloured vertex is bipartite |
| C1 | a vertex in a 3-part has ≥ 2 neighbours in P3 (minus the view, at a triangle); if it is adjacent to exactly one vertex of the K2 component of Z (of the triangle minus the view), it has ≥ 3 | SIZE_FIRST Lemma C1 (`pb_nbrs_two_0/1`); 5′(a) for the view |
| F | a club vertex in a 3-part has ≥ 2 neighbours in the other 3-part | my own derivation, see below (the documents do not define F6) |
| λ | a, b, the entrants and every vertex seen entering or leaving P3 have degree 9 | K2X §8(b) Lemma λ (I checked the proof); S3F fails |
| deg | 8 ≤ d(v) ≤ 9 | 9-critical, Δ = 9 |
| K6 | no K6 among named vertices (all 6-sets up front when ≤ 20 vertices, else lazy cuts) | ω ≤ 5 |
| excl | a "new" exit is not adjacent, inside its new part, to the members of a listed club that it does not join | case definition: if it joined, it would be a listed role (another case) |
| mid | j = 2 and a = w1 (b = w1): KA (KB) = {w1, e′, g1, g2}; g2 leaves it with exactly 3 neighbours in the other 3-part, or into P3 with 2 there and then S3F failed | K2X §1, §8(e) |
| **stage 3a** | | |
| DO | departed originals of R at m1 and of S at its moment: if the K4 has k moved members there are exactly k − 1 named vertices, each moved, in the other 3-part, adjacent to every unmoved member, to each other and to a moved member; (pool group H, 3) | K2X §8(d) (I checked the argument, in the restricted form) |
| late | all neighbours of a in its part in epochs 2 and 3, and of b in epoch 3, are named (pool group L, 4: each of the two clubs is active at most twice more, one arrival each time) | "no fourth activation before the third entry" |
| **stage 3b** | | |
| exch (not needed by any case, see (c)) | view u, named x in a part A: if u has ≤ 2 (A = P3: ≤ 1) neighbours in A − x, then x has at most that many in A | `Exchange.lean` `no_lower0/1/b`, `col_exch3/2` |
| vm | view u with exactly 3 neighbours in a 3-part q: for each named x among them, in the placement with u put into q, x satisfies A, 4(2), 4(2)′ as a view, and 6a towards the K3 that u left | `virtual_move0/1`; K2X §9(g) |

Not encoded although justified: the component form of 5(a) for 4 neighbours; FE and the K2 preference; the
activation in between for j = 2 as a state of its own (only when it is KA or KB); tie closure in general;
virtual moves of depth 2; Lemma 6(a) at virtual states (option `vm=2` exists, not run).
Optional and **not used** in the reported runs: naming all neighbours of the entrants (`name_e`, pool group N);
it did not refute any of the last four cases without virtual moves.

**F (my substitute for the undefined F6).** Let x ≠ u be in the 3-part P_i and P_k the other 3-part. If x has at
most 2 neighbours in P_k, moving x to P_k keeps both parts 3-colourable (`extend_le_two`) and keeps |P3|, so σ
does not go down: d_{P_k}(x) ≥ d_{P_i}(x), the latter counted without u. For a club vertex d_{P_i}(x) = 2 (K3, or
K4 minus the view), hence d_{P_k}(x) ≥ 2. The direction "out of P3" is not used anywhere.

**Checks of soundness that I could do.**
1. `static_test.py`: the static statements behind A (the lower bounds), 4(2), 4(2)′, 6a, C1 (both forms), F, exch, vm, checked by
   brute force on all size-first minimum (3,3,2) partitions of 400 graphs on 10–12 vertices that are not
   8-colourable: 240,760 partitions, 0 violations (`static_test.log`). The graphs are dense, so this is a narrow
   regime (F applied only 168 times), and it tests the statements, not their encoding.
2. Controls: with every constraint at t6, t7 removed (two entries only), stage 2 leaves 102 of 206 cases
   satisfiable (`run_control_base.log`), so the base facts are not contradictory in themselves.
   With all stage 3 facts the same control is satisfiable for the pattern II and III cases I tried and
   infeasible for the pattern I cases I tried (table in (c); (d) item 12). For I-4 and I-5 that looked like a
   bug and turned out to be the lemma of appendix A; for the other pattern I cases I have no explanation by hand.
3. Refutations traced by hand: the ping-pong cases (appendix A), pattern II with b = w1 (appendix A′), the
   cases that are empty by Binding (appendix B), and one branch of III-109 (III, j = 1, exits 0,0, nothing
   coincides), which ends in a K6 after five uses of Lemma 6(a) (not written up).
4. Ablations: see (c).
What I could **not** do: test the encoding against a real configuration (none exists for χ = Δ = 9, ω ≤ 5), or
have the code read by anyone. An unsound line in `model.py` would show up as "everything refuted", which is
what I report; treat the 206/206 with that in mind, and the agreement with K2X.md's intermediate lists as the
main external evidence.

## (c) Results

`results.json` (per case: verdict, stage, times), `results_table.md` = the table at the end of this file,
`run_stages.log`. Total 504 s. Stage 2: 191 refuted, each in under 8 s (build + solve). Case ids are pattern + index in the sorted list of all 206. Cases left after stage 2 (convention A ids):

| case | pattern, j, exits (a,b), coincidences | K2X name (my reading) | refuted by |
|---|---|---|---|
| I-4 | I, 1, (0,1), a = w1, b ∈ S | I 5 | 3b; by hand: appendix A |
| I-5 | I, 1, (0,1), a = w1 | I 4 | 3b; by hand: appendix A |
| I-6 | I, 1, (1,0), — | I 6 | 3a (DO alone, or late alone) |
| I-8 | I, 1, (1,1), — | I 8 | 3a (late alone) |
| I-28 | I, 2, (1,1), — | (refuted in K2X's first pass) | 3a (late alone) |
| I-35 | I, 2, (1,1), g2 ∈ S | I 32 | 3a (late alone) |
| II-39 | II, 1, (0,1), — | II 4 | 3a (DO alone) |
| II-41 | II, 1, (1,0), — | II 7 | 3a (DO alone, or late alone) |
| II-42 | II, 1, (1,0), a ∈ S | II 8 | 3a (DO alone) |
| II-44 | II, 1, (1,0), a ∈ S, b = w1 | II 10 | 3b |
| II-46 | II, 1, (1,0), b = w1 | II 9 | 3b |
| II-47 | II, 1, (1,1), — | II 13 | 3a (late alone) |
| II-51 | II, 2, (0,0), — | II 17 | 3a (late alone) |
| II-97 | II, 2, (1,1), — | II 62 | 3a (late alone) |
| III-127 | III, 1, (1,0), — | III 15 | 3a (late alone) |

**Ablations** (which families the refutations need; `abl*.log`).

| run | cases | refuted | not refuted | changed against the full run |
|---|---|---|---|---|
| stage 2 without Lemma λ | 206 | 191 | 15 | none |
| stage 2 without excl | 206 | 191 | 15 | none |
| stage 2 without C1 | first 109 (run stopped for time) | 77 | 32 | of these 109, the full stage 2 refutes 95 |
| stage 2 without F | (not run) | | | |
| stage 2 without 6a | (not run) | | | |
| stage 2 + late only | 15 | 9 | 6 | not refuted: I-4, I-5, II-39, II-42, II-44, II-46 |
| stage 2 + DO only | 15 | 4 | 11 | not refuted: I-4, I-5, I-8, I-28, I-35, II-44, II-46, II-47, II-51, II-97, III-127 |
| stage 3b without exch | 4 | 4 | 0 | not refuted: none |
| stage 3b without late | 4 | 4 | 0 | not refuted: none |
| stage 3b without DO | 4 | 0 | 4 | not refuted: I-4, I-5, II-44, II-46 |
| stage 3a without Lemma λ (the 11 cases it refutes) | 11 | 11 | 0 | not refuted: none |
| stage 3b (DO + vm) without Lemma λ (the 4 cases) | 4 | 4 | 0 | not refuted: none |

**Controls** (first two entries only: every constraint at t6, t7 removed).

| run | cases | satisfiable | infeasible |
|---|---|---|---|
| stage 2 facts | 206 | 102 | 104 |
| stage 3 facts (DO, late, vm), pattern I: I-0, I-1, I-2, I-3, I-4, I-5, I-6, I-7, I-8, I-9, I-10, I-11, I-28, I-35 | 14 | 0 | 14 |
| stage 3 facts (DO, late, vm, exch), pattern II: II-39, II-46, II-47, II-51 | 4 | 4 | 0 |
| stage 3 facts (DO, late, vm, exch), pattern III: III-127 | 1 | 1 | 0 |

## (d) Ambiguities and suspected errors in the documents

1. **K2X.md §1, "That gives 189 cases: 36 in pattern I, 73 in II, 80 in III."** I get 82 for III with the same
   reading that gives 36 and 73 (see (a)). The paragraph "Coincidences" says "Which of these the order of events
   allows is worked out in `k2x.py` (function `instances`)" and gives no list, so the 80 cannot be checked from
   the text. Suspected: two III cases dropped, possibly as K6 by inspection.
2. **K2X.md §1, "R at m1 is {e, e′, g1, g2} … j = 2: … g1 was the arrival".** For j = 1 the text does not say
   which of g1, g2 is the arrival at m1 or whether both may have moved. I allow: one of them is the arrival
   (called g1), the other unmoved or an earlier arrival.
3. **K2X.md §2, "F6", "no recolouring", "no size-enlarging exchange"; SWAP_README.md "F6 (single-vertex
   minimality)"; SIZE_FIRST.md "What is lost: F6 in the direction …".** F6 is never stated in the documents I was
   given, nor are the Rotation Lemma, Lemma R(b), Theorem T′, Proposition D (`CANONICAL.md` is not in the spec).
   I used only what I could derive: F above, C1, and the Lean statements.
4. **`d1AT_minimal_6to9.g6`.** K2_CLUB_LEMMA9P.md §7: "No induced d1-AT catalogue graph (11,604 + 81)"; K2X.md §2:
   "no catalogue graph". The file has 11,604 graphs; the "+ 81" is not in it, and no document says whether a
   degree condition on the vertices goes with a catalogue graph. By my brief I did not use the catalogue. (For
   the record, the standard fact needs none: an induced d1-choosable subgraph cannot occur in a vertex-critical
   graph with χ = Δ.) No refutation of mine needs it.
5. **`Lemma6a.lean`, header: "Do not cite this file as checked unless that README says it compiled."** The README
   is not in the spec and I have no Lean here. I used the three files as precise statements. I read `lemma_6a` and `extend_colouring` in
   full, and the statements and top-level proofs of `virtual_move0`, `no_lower0/1/b`, `nbr_le_one_b`,
   `pb_nbrs_two_0`; not the counting lemma `exch_no_lower` behind them. I did not compile anything.
6. **`Exchange.lean`, header: "That the neighbours of u form such a component (Lemma 4) is an input here, not
   proved."** So Lemma 4(1),(2) under size-first rest on the two audits (SIZE_FIRST.md "read … through a
   summarising reader", LEMMA9_AUDIT.md §1), not on Lean. Almost every refutation uses 4(2).
7. **LEMMA9_AUDIT.md §3, D4.** The text proves it inside Proposition L9 ("Run the claims with Lemma 6 replaced
   by its version for a K2 club"). I re-derived D4 directly: e1 is adjacent to every later arrival at R (6-S(b)
   of K2_CLUB_LEMMA9P.md §4.2 at each activation of R up to m2; I read that proof, it is Lemma 6(a) after one swap
   and I found no gap), so R minus e2 is complete to {e1, e2}, and at a later activation the arrival is too. Fine.
   D4 is used in my list (b does not join R in pattern I) and in the model.
8. **K2X.md §1 does not say that Z is not the active component of the first partition.** It follows from the
   start convention (LEMMA9_AUDIT.md §4: the first uncoloured vertex is homed in a 3-part), but K2_CLUB_LEMMA9P.md
   Theorem 5.1 still carries the case "Z is the active component at time 0" (8,688 instances there).
9. **K2X.md §8(b), Lemma λ** asks the start to minimise the number of degree-8 vertices in P3 among Π-minimum
   partitions. The proof is right as far as I can see, with P3 read as the part S3 of the partition (the
   uncoloured vertex excluded). It is a second normalisation of the start besides the start convention; the
   text says "compatible with every other rule" without argument. I see no conflict (both restrict the first
   partition only; the homing of the first vertex does not change S3). **None of my refutations needs λ**: with it
   switched off the verdicts of all three stages are the same ((c), ablations).
10. **K2X.md §4 / §8, table of survivors.** "I | 1 | 0 | 1 | a (ping-pong; the second entry follows at once)" is
    listed as consistent after the first two passes. By appendix A this history is contradictory already at the
    second entry, by Lemma 6(a) and C1; no long computation is needed. Not an error of the note, a simplification.
11. **SIZE_FIRST.md, "The second entries into K2 clubs that the old engine found consistent are ping-pongs".**
    By appendix A the sequence (X sends into Z, the exit returns to X, X sends into Z again) is impossible under
    ω ≤ 5. So those old candidates must violate Lemma 6(a), C1, Pairing or the start convention, or they are
    ping-pongs between different clubs; worth a look.
12. **Pattern I at the second entry.** With the stage 3 facts, my model has no solution for the first two entries
    alone in each of the 14 pattern-I cases I tried (all twelve with j = 1, and I-28, I-35), while the same control
    is satisfiable for the five pattern-II/III cases I tried. (Three of the twelve are empty by Binding, appendix B.) K2_CLUB_LEMMA9P.md §7 reports the same for its own
    model ("X sending both e1 and e2 with its whole history explicit is UNSAT"). If this is a theorem (no club
    sends the first two entrants of a K2 club), K2X.md §1 loses pattern I altogether; I have a hand argument
    only for the ping-pong sub-case, so for the rest this is a computed observation, or a sign of an unsound
    constraint in my stage 3a that I did not find.

## (e) What I did not do

* No independent checker of candidates, no second reading of `model.py`, no test of the encoding on a real graph.
* No unsat cores: for the refutations I only know which constraint families are needed (ablations), except the
  hand traces of appendices A, A′, B.
* Catalogue not used. Tie closure in general, virtual moves beyond depth 1, FE, the K2 preference, the activation
  in between as a separate state: not implemented.
* I did not verify Theorem T′, Proposition L9 for a path-club partner, or Lemma 4 under size-first beyond reading
  the audits; they are inputs ("first bad event", "no fourth activation", Lemma 4).
* The K2X sub-case splits of §9(h),(j) were not reproduced as such; my stage 3a reaches the same four cases
  differently (naming the later members of the club of a and b), and I did not compare sub-case by sub-case.
* Convention B was not run separately (every B-case is a union of A-cases, all refuted).
* Ablations of stage 2 without F and without 6a were not run; the one without C1 was stopped after 109 cases.

**Incident, for the record.** At 22:19:42 a file `REPORT.before_finalize.md` (a copy of this report as it then
was) appeared in my work folder and `finalize_report.py` was executed, while my own shell was in a `sleep`.
No command of mine does that and no script of mine contains that file name. Modification times show no other
file touched; a diff of that copy against this file shows only edits I made myself; I cut the generated sections
and regenerated them from the finished logs. I left the stray file where it is. If another process works in
`/home/claude/a2/work`, the independence of this folder should be checked by whoever started it.

## Appendix A. A club cannot send twice into a K2 leftover with the exit returning in between (argued by me)

*Setting.* A K4 X = {p, q, g, g′} ⊂ P_0 is active, S3F fails, p enters the K2 component {z, z′} of P3; the
triangle p z z′ sends z, and z has exactly the neighbours q, g, g′ in P_0 (it returns to X); S3F fails again and
q enters {p, z′}. Neither z nor z′ was ever a member of X. (Pattern I with a = w1, j = 1: p = e1, q = e2, z = a, z′ = b. Pattern III with b = w1, j = 1:
p = e2, q = e3, z = b, z′ = e1, and the next triangle is the third entry.) Claim: G has a K6.

1. q is unmoved at the first K4, so by Pairing its two P3-neighbours lie in one component; q ~ z′ (second
   entry), so q ~ z. Hence {z, z′, p, q} is a K4.
2. At the triangle T′ = {p, q, z′} take z′ uncoloured. {z, g, g′} is a K3 whole component of P_0 (the second K4
   minus q), z′ ~ z, and z′ has at most 4 neighbours in P_0. By Lemma 6(a), z′ is complete to it or adjacent to z
   only. Complete gives the K6 {z, z′, p, q, g, g′}. So z′ ≁ g, g′.
3. Neither g nor g′ is unmoved at the first K4: an unmoved one has two P3-neighbours in one component (Pairing),
   one of them z, so the other is z′. So the first K4 has two moved members, it is the second activation of X
   (start convention), and an original o of X left at the first, whose K4 was {p, q, o, g′} (g′ the earlier
   arrival). o ~ p, q, g′; o is not in P3 (it would be a third P3-neighbour of p), so o ∈ P_1 from then on.
4. At the first K4 take g (then g′) uncoloured. It is adjacent to z, not to z′, so by 5′(a) it has two more
   P3-neighbours: profile (3, 3, 3). Its three neighbours in P_1 are a K3 whole component (Lemma 4(2)); for g′
   this is the component T = {o, o′, o″} of o.
5. At the first K4, with g′ uncoloured: the partition (o; P_0 − g′, P_1 − o + g′, P3) is a partition into
   3-colourable, 3-colourable, bipartite sets (g′ has two neighbours in P_1 − o), and {p, q, g} is a K3 whole
   component of P_0 − g′. o has the neighbours p, q, g′, o′, o″ and at least two in P3 (C1), so at most two
   others. Lemma 6(a): o ~ g. So the three P_1-neighbours of g are T as well.
6. At the second K4 {z, q, g, g′}, with g uncoloured (P_1 has not changed): the partition
   (o; P_0 − g, P_1 − o + g, P3) is again of that kind, and {z, q, g′} is a K3 whole component of P_0 − g.
   o has the neighbours p (now in P3), q, g, g′, o′, o″ and a second P3-neighbour (C1), so at most two others.
   Lemma 6(a): o ~ z.
7. {z, p, q, g, g′, o} is a K6. ∎

Used: Pairing/S3F, Lemma 4(2), 4(5), 5′(a), Lemma 6(a) three times (twice on a partition that is only
colourable, not minimum), C1 twice, the start convention, deg ≤ 9. Not used: Lemma λ, exchanges, the third entry
(pattern I). My model refutes the two-entry control of these cases only with DO and vm switched on, and needs
K6, C1, 6a, S3F there (ablation), which is how the argument was found.

### Appendix A′. The same for pattern II with b = w1, j = 1 (argued by me)

R = {e1, e3, g, g′} ⊂ P_0 sends e1; later b joins R and R = {b, e3, g, g′} sends e3.
1. e3 is unmoved at the first K4 and e3 ~ b, so e3 ~ a (Pairing): {a, b, e1, e3} is a K4.
2. At T1 take a uncoloured: {e3, g, g′} is a K3 whole component of P_0 and a ~ e3. Complete would give the K6
   {a, b, e1, e3, g, g′} (b is a K4-mate of g, g′ later). So a ≁ g, g′ (Lemma 6(a)).
3. As in A.3, A.4, A.5 with z = b, z′ = a: g, g′ are both moved at the first K4, there is a departed original
   o ∈ P_1 with o ~ e1, e3, g′, each of g, g′ has profile (3, 3, 3) there, and o ~ g.
4. At the last K4 {b, e3, g, g′} each of g, g′ has degree 9 and 3 neighbours in P_0, so 3 in P_1 and 3 in P3, or
   4 in P_1 and 2 in P3. In the second case the two P3-neighbours lie in one component (5′(a)); one is e1, whose
   component is {e1, e2}; so the vertex is adjacent to e2. If both g and g′ are adjacent to e2, then
   {e1, e2, e3, g, g′, b} is a K6. So one of them, say g, has exactly 3 neighbours in P_1; o is one of them
   (o never leaves P_1), so they are a K3 whole component (Lemma 4(2)) containing o.
5. Partition (o; P_0 − g, P_1 − o + g, P3) at that moment: {b, e3, g′} is a K3 whole component of P_0 − g;
   o has the neighbours e1, e3, g, g′, its two mates in P_1 and a second P3-neighbour (C1), so at most two
   others. Lemma 6(a): o ~ b, and {b, e1, e3, g, g′, o} is a K6. ∎

So all four cases that needed stage 3b (my I-4, I-5, II-44, II-46) have a hand argument; the solver needs exactly
the families these arguments use (DO and vm; not exch, not late).

## Appendix B. Cases that are empty by Binding alone (found when a control came out infeasible)

Pattern I with a going to part 0 but not into R (9 of my cases, e.g. I-0): by Binding e2 ~ a. When a moves into
P_0 its three neighbours there are a K3 whole component (Lemma 4(2)); e2 is one of them and lies in the K3
component {e2, g1, g2} left by R. So a joins R, i.e. a = w1, against the case. The same in pattern III with b
going to part 1 but not into R (38 of my cases): e3 ~ b and e3 is still in R. K2X.md §1 lists these exits as
possible ("a goes to part 0 or 1, b goes to part 0 or 1"); they are harmless, the model refutes them at once.
(My first hand trace of I-0 went through T3 and Lemma 4(5); it is correct but not needed.)

## Appendix D. Pattern III under convention B (82 cases), for a diff against the other list

Notation: `g1=S` a member of S is one of g1, g2 (for j = 1 not told apart; for j = 2, g1 is the arrival at m1); `g1=S g2=S` both; `g2=a` / `g1=a` a is a member of R at m1; `w1=b` b is the arrival w1.

| j | exit a | exit b | cases | coincidence sets |
|---|---|---|---|---|
| 1 | 0 | 0 | 5 | —; g1=S; g1=S g2=S; g1=S w1=S; w1=S |
| 1 | 0 | 1 | 8 | —; g1=S; g1=S g2=S; g1=S g2=S w1=b; g1=S w1=S; g1=S w1=b; w1=S; w1=b |
| 1 | 1 | 0 | 9 | —; g1=S; g1=S g2=S; g1=S g2=a; g1=S g2=a w1=S; g1=S w1=S; g1=a; g1=a w1=S; w1=S |
| 1 | 1 | 1 | 14 | —; g1=S; g1=S g2=S; g1=S g2=S w1=b; g1=S g2=a; g1=S g2=a w1=S; g1=S g2=a w1=b; g1=S w1=S; g1=S w1=b; g1=a; g1=a w1=S; g1=a w1=b; w1=S; w1=b |
| 2 | 0 | 0 | 7 | —; g1=S; g1=S w1=S; g1=S w2=S; w1=S; w1=S w2=S; w2=S |
| 2 | 0 | 1 | 11 | —; g1=S; g1=S w1=S; g1=S w1=b; g1=S w1=b w2=S; g1=S w2=S; w1=S; w1=S w2=S; w1=b; w1=b w2=S; w2=S |
| 2 | 1 | 0 | 11 | —; g1=S; g1=S w1=S; g1=S w2=S; g1=a; g1=a w1=S; g1=a w1=S w2=S; g1=a w2=S; w1=S; w1=S w2=S; w2=S |
| 2 | 1 | 1 | 17 | —; g1=S; g1=S w1=S; g1=S w1=b; g1=S w1=b w2=S; g1=S w2=S; g1=a; g1=a w1=S; g1=a w1=S w2=S; g1=a w1=b; g1=a w1=b w2=S; g1=a w2=S; w1=S; w1=S w2=S; w1=b; w1=b w2=S; w2=S |

## Appendix C. All cases

| case | pattern | j | a to | b to | coincidences | verdict | refuted at stage | time (s), per stage run |
|---|---|---|---|---|---|---|---|---|
| I-0 | I | 1 | 0 | 0 | - | refuted | 2 | 2: 1.2 |
| I-1 | I | 1 | 0 | 0 | w1=a | refuted | 2 | 2: 0.8 |
| I-2 | I | 1 | 0 | 1 | - | refuted | 2 | 2: 1.5 |
| I-3 | I | 1 | 0 | 1 | b=S | refuted | 2 | 2: 1.1 |
| I-4 | I | 1 | 0 | 1 | b=S w1=a | refuted | 3b | 2: 1.0, 3a: 4.0, 3b: 22.0 |
| I-5 | I | 1 | 0 | 1 | w1=a | refuted | 3b | 2: 1.5, 3a: 5.3, 3b: 49.4 |
| I-6 | I | 1 | 1 | 0 | - | refuted | 3a | 2: 2.5, 3a: 8.0 |
| I-7 | I | 1 | 1 | 0 | a=S | refuted | 2 | 2: 1.2 |
| I-8 | I | 1 | 1 | 1 | - | refuted | 3a | 2: 2.0, 3a: 9.3 |
| I-9 | I | 1 | 1 | 1 | a=S | refuted | 2 | 2: 0.9 |
| I-10 | I | 1 | 1 | 1 | a=S b=S | refuted | 2 | 2: 0.8 |
| I-11 | I | 1 | 1 | 1 | b=S | refuted | 2 | 2: 0.8 |
| I-12 | I | 2 | 0 | 0 | - | refuted | 2 | 2: 2.1 |
| I-13 | I | 2 | 0 | 0 | g2=S | refuted | 2 | 2: 1.4 |
| I-14 | I | 2 | 0 | 0 | g2=S w1=a | refuted | 2 | 2: 0.8 |
| I-15 | I | 2 | 0 | 0 | w1=a | refuted | 2 | 2: 1.1 |
| I-16 | I | 2 | 0 | 1 | - | refuted | 2 | 2: 1.9 |
| I-17 | I | 2 | 0 | 1 | b=S | refuted | 2 | 2: 1.9 |
| I-18 | I | 2 | 0 | 1 | b=S g2=S | refuted | 2 | 2: 0.9 |
| I-19 | I | 2 | 0 | 1 | b=S g2=S w1=a | refuted | 2 | 2: 0.7 |
| I-20 | I | 2 | 0 | 1 | b=S w1=a | refuted | 2 | 2: 1.1 |
| I-21 | I | 2 | 0 | 1 | g2=S | refuted | 2 | 2: 1.4 |
| I-22 | I | 2 | 0 | 1 | g2=S w1=a | refuted | 2 | 2: 0.9 |
| I-23 | I | 2 | 0 | 1 | w1=a | refuted | 2 | 2: 1.4 |
| I-24 | I | 2 | 1 | 0 | - | refuted | 2 | 2: 2.3 |
| I-25 | I | 2 | 1 | 0 | a=S | refuted | 2 | 2: 1.5 |
| I-26 | I | 2 | 1 | 0 | a=S g2=S | refuted | 2 | 2: 0.9 |
| I-27 | I | 2 | 1 | 0 | g2=S | refuted | 2 | 2: 1.5 |
| I-28 | I | 2 | 1 | 1 | - | refuted | 3a | 2: 2.1, 3a: 10.1 |
| I-29 | I | 2 | 1 | 1 | a=S | refuted | 2 | 2: 1.1 |
| I-30 | I | 2 | 1 | 1 | a=S b=S | refuted | 2 | 2: 1.0 |
| I-31 | I | 2 | 1 | 1 | a=S b=S g2=S | refuted | 2 | 2: 0.7 |
| I-32 | I | 2 | 1 | 1 | a=S g2=S | refuted | 2 | 2: 1.1 |
| I-33 | I | 2 | 1 | 1 | b=S | refuted | 2 | 2: 1.4 |
| I-34 | I | 2 | 1 | 1 | b=S g2=S | refuted | 2 | 2: 0.9 |
| I-35 | I | 2 | 1 | 1 | g2=S | refuted | 3a | 2: 1.7, 3a: 8.0 |
| II-36 | II | 1 | 0 | 0 | - | refuted | 2 | 2: 1.2 |
| II-37 | II | 1 | 0 | 0 | w1=S | refuted | 2 | 2: 0.9 |
| II-38 | II | 1 | 0 | 0 | w1=b | refuted | 2 | 2: 0.9 |
| II-39 | II | 1 | 0 | 1 | - | refuted | 3a | 2: 2.2, 3a: 8.4 |
| II-40 | II | 1 | 0 | 1 | w1=S | refuted | 2 | 2: 1.1 |
| II-41 | II | 1 | 1 | 0 | - | refuted | 3a | 2: 1.9, 3a: 9.2 |
| II-42 | II | 1 | 1 | 0 | a=S | refuted | 3a | 2: 1.4, 3a: 5.4 |
| II-43 | II | 1 | 1 | 0 | a=S w1=S | refuted | 2 | 2: 0.8 |
| II-44 | II | 1 | 1 | 0 | a=S w1=b | refuted | 3b | 2: 0.9, 3a: 4.1, 3b: 22.4 |
| II-45 | II | 1 | 1 | 0 | w1=S | refuted | 2 | 2: 1.1 |
| II-46 | II | 1 | 1 | 0 | w1=b | refuted | 3b | 2: 1.3, 3a: 6.0, 3b: 44.6 |
| II-47 | II | 1 | 1 | 1 | - | refuted | 3a | 2: 1.8, 3a: 7.2 |
| II-48 | II | 1 | 1 | 1 | a=S | refuted | 2 | 2: 1.2 |
| II-49 | II | 1 | 1 | 1 | a=S w1=S | refuted | 2 | 2: 0.7 |
| II-50 | II | 1 | 1 | 1 | w1=S | refuted | 2 | 2: 1.1 |
| II-51 | II | 2 | 0 | 0 | - | refuted | 3a | 2: 2.4, 3a: 9.2 |
| II-52 | II | 2 | 0 | 0 | g2=S | refuted | 2 | 2: 2.3 |
| II-53 | II | 2 | 0 | 0 | g2=S w1=a | refuted | 2 | 2: 0.8 |
| II-54 | II | 2 | 0 | 0 | g2=S w1=a w2=S | refuted | 2 | 2: 0.6 |
| II-55 | II | 2 | 0 | 0 | g2=S w1=a w2=b | refuted | 2 | 2: 0.6 |
| II-56 | II | 2 | 0 | 0 | g2=S w2=S | refuted | 2 | 2: 0.9 |
| II-57 | II | 2 | 0 | 0 | g2=S w2=b | refuted | 2 | 2: 0.8 |
| II-58 | II | 2 | 0 | 0 | w1=S | refuted | 2 | 2: 1.5 |
| II-59 | II | 2 | 0 | 0 | w1=S w2=S | refuted | 2 | 2: 1.0 |
| II-60 | II | 2 | 0 | 0 | w1=a | refuted | 2 | 2: 1.2 |
| II-61 | II | 2 | 0 | 0 | w1=a w2=S | refuted | 2 | 2: 1.1 |
| II-62 | II | 2 | 0 | 0 | w1=a w2=b | refuted | 2 | 2: 1.3 |
| II-63 | II | 2 | 0 | 0 | w1=b | refuted | 2 | 2: 1.9 |
| II-64 | II | 2 | 0 | 0 | w1=b w2=S | refuted | 2 | 2: 1.5 |
| II-65 | II | 2 | 0 | 0 | w2=S | refuted | 2 | 2: 2.8 |
| II-66 | II | 2 | 0 | 0 | w2=b | refuted | 2 | 2: 1.3 |
| II-67 | II | 2 | 0 | 1 | - | refuted | 2 | 2: 3.5 |
| II-68 | II | 2 | 0 | 1 | g2=S | refuted | 2 | 2: 1.4 |
| II-69 | II | 2 | 0 | 1 | g2=S w1=a | refuted | 2 | 2: 1.4 |
| II-70 | II | 2 | 0 | 1 | g2=S w1=a w2=S | refuted | 2 | 2: 1.1 |
| II-71 | II | 2 | 0 | 1 | g2=S w2=S | refuted | 2 | 2: 1.5 |
| II-72 | II | 2 | 0 | 1 | w1=S | refuted | 2 | 2: 3.0 |
| II-73 | II | 2 | 0 | 1 | w1=S w2=S | refuted | 2 | 2: 1.8 |
| II-74 | II | 2 | 0 | 1 | w1=a | refuted | 2 | 2: 2.4 |
| II-75 | II | 2 | 0 | 1 | w1=a w2=S | refuted | 2 | 2: 2.2 |
| II-76 | II | 2 | 0 | 1 | w2=S | refuted | 2 | 2: 2.9 |
| II-77 | II | 2 | 1 | 0 | - | refuted | 2 | 2: 7.6 |
| II-78 | II | 2 | 1 | 0 | a=S | refuted | 2 | 2: 1.8 |
| II-79 | II | 2 | 1 | 0 | a=S g2=S | refuted | 2 | 2: 0.9 |
| II-80 | II | 2 | 1 | 0 | a=S g2=S w2=S | refuted | 2 | 2: 0.8 |
| II-81 | II | 2 | 1 | 0 | a=S g2=S w2=b | refuted | 2 | 2: 0.7 |
| II-82 | II | 2 | 1 | 0 | a=S w1=S | refuted | 2 | 2: 1.3 |
| II-83 | II | 2 | 1 | 0 | a=S w1=S w2=S | refuted | 2 | 2: 0.9 |
| II-84 | II | 2 | 1 | 0 | a=S w1=b | refuted | 2 | 2: 1.2 |
| II-85 | II | 2 | 1 | 0 | a=S w1=b w2=S | refuted | 2 | 2: 0.7 |
| II-86 | II | 2 | 1 | 0 | a=S w2=S | refuted | 2 | 2: 1.2 |
| II-87 | II | 2 | 1 | 0 | a=S w2=b | refuted | 2 | 2: 1.1 |
| II-88 | II | 2 | 1 | 0 | g2=S | refuted | 2 | 2: 1.6 |
| II-89 | II | 2 | 1 | 0 | g2=S w2=S | refuted | 2 | 2: 1.0 |
| II-90 | II | 2 | 1 | 0 | g2=S w2=b | refuted | 2 | 2: 1.0 |
| II-91 | II | 2 | 1 | 0 | w1=S | refuted | 2 | 2: 1.8 |
| II-92 | II | 2 | 1 | 0 | w1=S w2=S | refuted | 2 | 2: 1.1 |
| II-93 | II | 2 | 1 | 0 | w1=b | refuted | 2 | 2: 1.5 |
| II-94 | II | 2 | 1 | 0 | w1=b w2=S | refuted | 2 | 2: 0.9 |
| II-95 | II | 2 | 1 | 0 | w2=S | refuted | 2 | 2: 1.6 |
| II-96 | II | 2 | 1 | 0 | w2=b | refuted | 2 | 2: 1.8 |
| II-97 | II | 2 | 1 | 1 | - | refuted | 3a | 2: 3.4, 3a: 8.5 |
| II-98 | II | 2 | 1 | 1 | a=S | refuted | 2 | 2: 1.5 |
| II-99 | II | 2 | 1 | 1 | a=S g2=S | refuted | 2 | 2: 0.9 |
| II-100 | II | 2 | 1 | 1 | a=S g2=S w2=S | refuted | 2 | 2: 0.7 |
| II-101 | II | 2 | 1 | 1 | a=S w1=S | refuted | 2 | 2: 1.4 |
| II-102 | II | 2 | 1 | 1 | a=S w1=S w2=S | refuted | 2 | 2: 1.1 |
| II-103 | II | 2 | 1 | 1 | a=S w2=S | refuted | 2 | 2: 1.5 |
| II-104 | II | 2 | 1 | 1 | g2=S | refuted | 2 | 2: 1.9 |
| II-105 | II | 2 | 1 | 1 | g2=S w2=S | refuted | 2 | 2: 1.3 |
| II-106 | II | 2 | 1 | 1 | w1=S | refuted | 2 | 2: 2.1 |
| II-107 | II | 2 | 1 | 1 | w1=S w2=S | refuted | 2 | 2: 1.0 |
| II-108 | II | 2 | 1 | 1 | w2=S | refuted | 2 | 2: 1.5 |
| III-109 | III | 1 | 0 | 0 | - | refuted | 2 | 2: 1.7 |
| III-110 | III | 1 | 0 | 0 | g1=S | refuted | 2 | 2: 0.9 |
| III-111 | III | 1 | 0 | 0 | g1=S g2=S | refuted | 2 | 2: 0.7 |
| III-112 | III | 1 | 0 | 0 | g1=S w1=S | refuted | 2 | 2: 0.6 |
| III-113 | III | 1 | 0 | 0 | g2=S | refuted | 2 | 2: 1.0 |
| III-114 | III | 1 | 0 | 0 | g2=S w1=S | refuted | 2 | 2: 0.7 |
| III-115 | III | 1 | 0 | 0 | w1=S | refuted | 2 | 2: 1.1 |
| III-116 | III | 1 | 0 | 1 | - | refuted | 2 | 2: 1.5 |
| III-117 | III | 1 | 0 | 1 | g1=S | refuted | 2 | 2: 0.9 |
| III-118 | III | 1 | 0 | 1 | g1=S g2=S | refuted | 2 | 2: 0.7 |
| III-119 | III | 1 | 0 | 1 | g1=S g2=S w1=b | refuted | 2 | 2: 0.5 |
| III-120 | III | 1 | 0 | 1 | g1=S w1=S | refuted | 2 | 2: 0.7 |
| III-121 | III | 1 | 0 | 1 | g1=S w1=b | refuted | 2 | 2: 0.7 |
| III-122 | III | 1 | 0 | 1 | g2=S | refuted | 2 | 2: 0.9 |
| III-123 | III | 1 | 0 | 1 | g2=S w1=S | refuted | 2 | 2: 0.8 |
| III-124 | III | 1 | 0 | 1 | g2=S w1=b | refuted | 2 | 2: 0.7 |
| III-125 | III | 1 | 0 | 1 | w1=S | refuted | 2 | 2: 1.1 |
| III-126 | III | 1 | 0 | 1 | w1=b | refuted | 2 | 2: 1.4 |
| III-127 | III | 1 | 1 | 0 | - | refuted | 3a | 2: 2.2, 3a: 9.2 |
| III-128 | III | 1 | 1 | 0 | g1=S | refuted | 2 | 2: 0.9 |
| III-129 | III | 1 | 1 | 0 | g1=S g2=S | refuted | 2 | 2: 0.7 |
| III-130 | III | 1 | 1 | 0 | g1=S g2=a | refuted | 2 | 2: 0.7 |
| III-131 | III | 1 | 1 | 0 | g1=S g2=a w1=S | refuted | 2 | 2: 0.6 |
| III-132 | III | 1 | 1 | 0 | g1=S w1=S | refuted | 2 | 2: 0.8 |
| III-133 | III | 1 | 1 | 0 | g1=a | refuted | 2 | 2: 1.0 |
| III-134 | III | 1 | 1 | 0 | g1=a w1=S | refuted | 2 | 2: 1.0 |
| III-135 | III | 1 | 1 | 0 | g2=S | refuted | 2 | 2: 1.0 |
| III-136 | III | 1 | 1 | 0 | g2=S w1=S | refuted | 2 | 2: 0.6 |
| III-137 | III | 1 | 1 | 0 | g2=a | refuted | 2 | 2: 0.9 |
| III-138 | III | 1 | 1 | 0 | g2=a w1=S | refuted | 2 | 2: 0.6 |
| III-139 | III | 1 | 1 | 0 | w1=S | refuted | 2 | 2: 1.1 |
| III-140 | III | 1 | 1 | 1 | - | refuted | 2 | 2: 1.4 |
| III-141 | III | 1 | 1 | 1 | g1=S | refuted | 2 | 2: 0.8 |
| III-142 | III | 1 | 1 | 1 | g1=S g2=S | refuted | 2 | 2: 0.6 |
| III-143 | III | 1 | 1 | 1 | g1=S g2=S w1=b | refuted | 2 | 2: 0.4 |
| III-144 | III | 1 | 1 | 1 | g1=S g2=a | refuted | 2 | 2: 0.7 |
| III-145 | III | 1 | 1 | 1 | g1=S g2=a w1=S | refuted | 2 | 2: 0.5 |
| III-146 | III | 1 | 1 | 1 | g1=S g2=a w1=b | refuted | 2 | 2: 0.5 |
| III-147 | III | 1 | 1 | 1 | g1=S w1=S | refuted | 2 | 2: 0.6 |
| III-148 | III | 1 | 1 | 1 | g1=S w1=b | refuted | 2 | 2: 0.7 |
| III-149 | III | 1 | 1 | 1 | g1=a | refuted | 2 | 2: 0.8 |
| III-150 | III | 1 | 1 | 1 | g1=a w1=S | refuted | 2 | 2: 0.6 |
| III-151 | III | 1 | 1 | 1 | g1=a w1=b | refuted | 2 | 2: 0.6 |
| III-152 | III | 1 | 1 | 1 | g2=S | refuted | 2 | 2: 0.9 |
| III-153 | III | 1 | 1 | 1 | g2=S w1=S | refuted | 2 | 2: 1.3 |
| III-154 | III | 1 | 1 | 1 | g2=S w1=b | refuted | 2 | 2: 0.6 |
| III-155 | III | 1 | 1 | 1 | g2=a | refuted | 2 | 2: 0.9 |
| III-156 | III | 1 | 1 | 1 | g2=a w1=S | refuted | 2 | 2: 0.6 |
| III-157 | III | 1 | 1 | 1 | g2=a w1=b | refuted | 2 | 2: 0.6 |
| III-158 | III | 1 | 1 | 1 | w1=S | refuted | 2 | 2: 1.0 |
| III-159 | III | 1 | 1 | 1 | w1=b | refuted | 2 | 2: 0.8 |
| III-160 | III | 2 | 0 | 0 | - | refuted | 2 | 2: 1.7 |
| III-161 | III | 2 | 0 | 0 | g1=S | refuted | 2 | 2: 1.3 |
| III-162 | III | 2 | 0 | 0 | g1=S w1=S | refuted | 2 | 2: 0.9 |
| III-163 | III | 2 | 0 | 0 | g1=S w2=S | refuted | 2 | 2: 0.9 |
| III-164 | III | 2 | 0 | 0 | w1=S | refuted | 2 | 2: 1.3 |
| III-165 | III | 2 | 0 | 0 | w1=S w2=S | refuted | 2 | 2: 0.9 |
| III-166 | III | 2 | 0 | 0 | w2=S | refuted | 2 | 2: 1.4 |
| III-167 | III | 2 | 0 | 1 | - | refuted | 2 | 2: 2.4 |
| III-168 | III | 2 | 0 | 1 | g1=S | refuted | 2 | 2: 1.9 |
| III-169 | III | 2 | 0 | 1 | g1=S w1=S | refuted | 2 | 2: 1.3 |
| III-170 | III | 2 | 0 | 1 | g1=S w1=b | refuted | 2 | 2: 0.9 |
| III-171 | III | 2 | 0 | 1 | g1=S w1=b w2=S | refuted | 2 | 2: 0.7 |
| III-172 | III | 2 | 0 | 1 | g1=S w2=S | refuted | 2 | 2: 0.9 |
| III-173 | III | 2 | 0 | 1 | w1=S | refuted | 2 | 2: 1.6 |
| III-174 | III | 2 | 0 | 1 | w1=S w2=S | refuted | 2 | 2: 1.1 |
| III-175 | III | 2 | 0 | 1 | w1=b | refuted | 2 | 2: 1.3 |
| III-176 | III | 2 | 0 | 1 | w1=b w2=S | refuted | 2 | 2: 0.8 |
| III-177 | III | 2 | 0 | 1 | w2=S | refuted | 2 | 2: 1.3 |
| III-178 | III | 2 | 1 | 0 | - | refuted | 2 | 2: 1.6 |
| III-179 | III | 2 | 1 | 0 | g1=S | refuted | 2 | 2: 1.4 |
| III-180 | III | 2 | 1 | 0 | g1=S w1=S | refuted | 2 | 2: 0.9 |
| III-181 | III | 2 | 1 | 0 | g1=S w2=S | refuted | 2 | 2: 0.9 |
| III-182 | III | 2 | 1 | 0 | g1=a | refuted | 2 | 2: 1.4 |
| III-183 | III | 2 | 1 | 0 | g1=a w1=S | refuted | 2 | 2: 0.9 |
| III-184 | III | 2 | 1 | 0 | g1=a w1=S w2=S | refuted | 2 | 2: 0.6 |
| III-185 | III | 2 | 1 | 0 | g1=a w2=S | refuted | 2 | 2: 1.0 |
| III-186 | III | 2 | 1 | 0 | w1=S | refuted | 2 | 2: 1.3 |
| III-187 | III | 2 | 1 | 0 | w1=S w2=S | refuted | 2 | 2: 1.0 |
| III-188 | III | 2 | 1 | 0 | w2=S | refuted | 2 | 2: 1.3 |
| III-189 | III | 2 | 1 | 1 | - | refuted | 2 | 2: 1.7 |
| III-190 | III | 2 | 1 | 1 | g1=S | refuted | 2 | 2: 1.3 |
| III-191 | III | 2 | 1 | 1 | g1=S w1=S | refuted | 2 | 2: 0.9 |
| III-192 | III | 2 | 1 | 1 | g1=S w1=b | refuted | 2 | 2: 0.9 |
| III-193 | III | 2 | 1 | 1 | g1=S w1=b w2=S | refuted | 2 | 2: 0.7 |
| III-194 | III | 2 | 1 | 1 | g1=S w2=S | refuted | 2 | 2: 0.9 |
| III-195 | III | 2 | 1 | 1 | g1=a | refuted | 2 | 2: 1.1 |
| III-196 | III | 2 | 1 | 1 | g1=a w1=S | refuted | 2 | 2: 1.5 |
| III-197 | III | 2 | 1 | 1 | g1=a w1=S w2=S | refuted | 2 | 2: 0.6 |
| III-198 | III | 2 | 1 | 1 | g1=a w1=b | refuted | 2 | 2: 0.8 |
| III-199 | III | 2 | 1 | 1 | g1=a w1=b w2=S | refuted | 2 | 2: 0.7 |
| III-200 | III | 2 | 1 | 1 | g1=a w2=S | refuted | 2 | 2: 0.8 |
| III-201 | III | 2 | 1 | 1 | w1=S | refuted | 2 | 2: 1.2 |
| III-202 | III | 2 | 1 | 1 | w1=S w2=S | refuted | 2 | 2: 0.8 |
| III-203 | III | 2 | 1 | 1 | w1=b | refuted | 2 | 2: 1.1 |
| III-204 | III | 2 | 1 | 1 | w1=b w2=S | refuted | 2 | 2: 0.8 |
| III-205 | III | 2 | 1 | 1 | w2=S | refuted | 2 | 2: 1.2 |
