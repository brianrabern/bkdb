# Referee report 6 (L9): Proposition L9 and the hand inputs of the K2 computation

19 December 2026. Adversarial reading by an agent that had not seen the work. Scope: `docs/archive/LEMMA9_AUDIT.md` (all),
`research/swap/hist/K2X.md` §8(a), (b), (d), §9(f), (g), with `SIZE_FIRST.md`, `K6_REDUCTION.md`, parts of
`CANONICAL.md`, and section 2 of Cranston–Rabern (arXiv 1305.3526v3) first-hand.

**Outcome in one line.** No fatal error found in A–H. One false step in the path-club case of Proposition L9 (the
conclusion survives; the text that replaced it during this review is still incomplete), one statement in K2X §8(d)
that is false as written (the code applies it only where it is true), one input that is vacuous, and several
wordings that claim more than is proved.

**Files changed under me.** `docs/archive/LEMMA9_AUDIT.md` and `research/swap/hist/CANONICAL.md` were edited at 15:13 while
I was working (uncommitted; another referee's `REPORT6_T.md` appeared at 15:12). I read the audit as it stood before
that edit and then re-read the changed bullet (lines 70–76). `K2X.md`, `SIZE_FIRST.md`, `K6_REDUCTION.md` did not
change. I did not read `REPORT6_T.md` (one grep for the label "N3" only).

---

## Findings

### 1. ERROR (local, conclusion survives), then GAP in the replacement — `LEMMA9_AUDIT.md` §3, path-club bullet

*Earlier text:* "adjacent to c_{j+1}, which was an inner vertex of the path x_i entered".

False for (i, j) = (0, L−1): c_L is an end of the fresh path c_1 … c_L. Also false in the companion clause for
(i, j) = (1, L): the path x_1 entered is c_2 … c_L e, and e is an end of it. So the "inner vertex" reason does not
exclude the mate pairs (e, x_{L−1}) and (x_1, x_L).

*Current text (after the 15:13 edit):* "the only pair of entrants that can be mates is (e, x_L)", justified by
alternation of origin parts alone.

GAP: alternation (Lemma R(b)) only gives that mates x_i, x_j have j − i even. It does not exclude (0, 2), (1, 3),
(2, L) and the like. Both steps are needed:

1. Lemma R(b): consecutive entrants have different origin parts, so mates have j − i even. (This removes
   (0, L−1) and (1, L), since L is even.)
2. For j − i even and ≥ 2: if j < L, x_j ~ c_{j+1}, and c_{j+1} is inner in the path x_i entered (for i = 0 because
   3 ≤ j+1 ≤ L−1; for i ≥ 1 because the ends are x_{i−1} and c_{i+1}). If j = L and i ≥ 2, x_L ~ e and e is inner
   (ends x_{i−1} ≠ e and c_{i+1}). An unmoved mate of x_i has exactly two P3-neighbours at x_i's entry, both ends of
   one component (Named neighbourhood), so it is adjacent to no inner vertex. Only (0, L) is left.

I checked every pair this way; the conclusion "the second send is the exhausting entry" is right. Fix: restore the
inner-vertex argument for same-parity pairs next to the parity sentence.

### 2. ERROR in the statement (not in the code) — `K2X.md` §8(d), departed originals

*Claim:* "It is not in P3 (it would be a P3-neighbour of the entrant".

As a statement about every sending K4 this fails. At R's second send the earlier entrant sent by R (e1 in patterns
I and II, e2 in pattern III) is a departed original member of R, it is in P3, and it is one of the entrant's two
P3-neighbours. The argument given ("those are the two vertices of the component") does not exclude it; it only
shows a departed original in P3 must be one of those two vertices.

Where the clause is true: at R's first listed send and at S's send. There the two vertices of the component are
unmoved originals of P3 (a, b) or entrants from the other 3-part, so neither was ever in the sending club. I checked
all three patterns. `k2x.py` (lines 250–291) imposes the constraint exactly at `t in (m1, ms)`, so the computation
is not affected.

Fix: say "a departed original other than an earlier entrant of the same K2 club", or restrict the statement to
R's first send and S's send, as the code comment already does.

The other clauses I derived and could not break: a K4 with k moved members is the club's k-th activation (needs the
start convention); the k−1 departed originals are adjacent to the entrant, to every unmoved member and to each other
(all are members of the original K3); each is adjacent to every arrival present when it left, and arrivals never
leave, so to at least one moved member of the current K4; it is in the other 3-part, in a component that was an
active K4 when it arrived, and it has used its one move. Three ghosts suffice (R at m1 has at most one departed
original, S at most two; a vertex cannot be an original of both clubs).

### 3. NOTE — `K2X.md` §8(d), "last arrival's home (GF)" is vacuous

*Claim:* "exactly 3 neighbours in the other 3-part or exactly 2 in P3".

True, but for every member of every active K4 taken as the uncoloured vertex, by counting alone: 3 in the K4, at
least 3 and 2 elsewhere, degree at most 9, so (other 3-part, P3) is (3,2), (3,3) or (4,2). The "previous home"
reason does not apply to the initial vertex under the start convention; the conclusion holds for it anyway. The
engine already imposes these bounds in every view, so GF adds nothing. Re-run with `GF=0` (rounds 80, TL 60): I 6,
II 4, II 7, II 8, II 10 are still INFEASIBLE (21 s, 14 s, 14 s, 8 s, 113 s on a loaded machine). I 5 and II 9 not
re-run. So §8's "departed originals and the last arrival's home 7" should read "departed originals 7" (5 of 7
confirmed).

### 4. NOTE — `K2X.md` §8(a) and §9(g): "everything holds there too" claims too much

*Claims:* "So everything holds there too"; "every fact holds in it with v uncoloured".

What holds in a partition reached by a size-and-σ-preserving exchange or by a virtual move is everything that
depends on the partition alone: Lemma 4(1), (2), (4), (5), Lemma 5(a), Lemma 6(a), F6 between the 3-parts, no
enlarging exchange, no σ-lowering exchange, no colouring. What does not transfer: anything about the history
(full clubs of named vertices, who has moved, S3F having failed, Lemma λ's degree 9, c-minimality if Π is taken
with c, minimality of the number of degree-8 vertices in P3). I read `tie_fact`, `six_a`, `vm_moves`, `vm_view`,
`vm_violations` and the recursion into `view_violations` / `sigma_violations` in `hist.py`: only partition-level
facts are applied there ('col', 'full', 'adj', 'end', 'f6', '6a', exchanges). So the code is within what is true.
I did not verify the nogood generalisation (`tf_lits`, `nogood_lits`, `vm_lits`).

Checked by hand: a virtual move (u uncoloured with exactly 3 neighbours T in a 3-part q, u into q, v ∈ T out) keeps
all sizes; σ changes by 2 − 2 = 0; the new parts are colourable; views of an active K4 or cycle are σ-neutral too.
The tie recursion requires that the vertices put into P3 have no unnamed P3-neighbour, which keeps the named
components closed.

*Wording:* §9(g) "a legal move of the sequence that the rules did not choose". The moving vertex u has usually
moved already, so it is not a move of a once-only sequence. Irrelevant for the facts used.

### 5. NOTE — "first bad event" is automatically the only bad event

*Claim (audit §3):* "the first bad event is not the fourth activation".

A bad event leaves an active component with no unmoved vertex, so the sequence stops there; a sequence has at most
one bad event. Every use of "would be a bad event before" that I checked (audit §3; K2X §1 "j ≤ 2", §9(h), §9(j))
is the statement "the sequence would already have stopped". None uses that another club is not exhausted later.
The three parts are therefore not circular, provided all three are run under one rule set (S3F, K2 preference,
canonical exit, rule C′, start convention; Lemma λ's choice of start for K2X).

Two things in the audit are stronger than needed:
* §2 table: "Claim 1 needs Y to be active at most once between d and b". It does not: v_a ∈ Y from a+1 on and
  v_{b+1} is an original member of Y, so both are in Y_d whatever Y did in between. The paper's hypothesis (iii) is
  not used in the adapted proof.
* §5: "a move is never blocked". Joinedness is not a blocking condition in the adapted scheme; the sentence and its
  reference to the table of `K6_REDUCTION.md` §4(b) are not needed for Lemma 9′. I did not check the reducibility
  entry (K3 ∨ P4) of that table.

### 6. NOTE — Lemma 5's standing hypotheses and the K2 partner (audit §1)

*Claim:* "No partition, no minimality."

Correct, but the paper's Lemma 5 assumes chromatic number at least 4 for the active part and at least 3 for the
others, so with a K2 club as partner the paper's Lemma 6 cannot be cited. I went through the paper's proofs: parts
(a) and (b) of Lemma 5 never use those bounds; only (c) uses "at least 4", for the active part, and (c) serves
Lemma 8, which is not needed. The project's 6-S (`K2_CLUB_LEMMA9P.md` §4.2) is a correct direct proof of 6(b) for a
K2 partner; I re-derived it independently (the bound "at most 4 neighbours in P_0 minus u" comes from 9 − 2 − 3).

### 7. NOTE — Lemma λ: correct; one definitional loose end

*Claim:* "every vertex that leaves P3 during the sequence has degree 9".

Derivation: the set P3 changes only at an exit from an active cycle, by −y +entrant; every entrant has profile
(3, ≥4, ≥2) because S3F failed, so degree 9; the partition after the exit is again size-maximum and σ-minimum with
one degree-8 vertex fewer in P3 if deg y = 8. Correct. It needs: δ(G) ≥ 8 (vertex-critical), S3F at every K4
including the first (start convention), and that the minimum is taken over all size-maximum σ-minimum partitions
with any uncoloured vertex. Compatible with the start convention (which only chooses a home for v0).

Loose end: `SIZE_FIRST.md` defines Π-minimum with a third criterion "then c minimum"; `CANONICAL.md` and the audit
use only (|S3|, σ). Nothing I read in the chain uses c. If c is kept, λ's criterion must come after it
(lexicographically last), which works because moves preserve c. Say which definition is in force.

### 8. NOTE — independent test of D4 has little power

Brute force, own code (`/tmp/ref6/d4test.py`, not in the repository), in the (3,2) analogue at Δ = 6 where the
proof of D4 goes through word for word (6 − 2 = 4 = 9 − 2 − 3): graphs on 11 vertices with χ = Δ = 6 and ω ≤ 5
(complement of the Andrásfai graph, C5 blown up to cliques of sizes (2,2,2,2,3) and (1,3,2,2,3), 4 random ones).
All size-first partitions and all move sequences enumerated (7 graphs; two of the random ones give the same counts
as a named one and are probably isomorphic to it). Lemma 4(1): 0 failures in 192 checks on minimum partitions,
612–834 failures per graph on size-maximum partitions that are not σ-minimum. Lemma 6(b) for a K2 partner:
112 instances, 0 failures. A K4 club sending two vertices into one K2 club: 48 occurrences in two graphs
(isomorphic, I believe); the earlier entrant was joined to the K4 each time and the club was never active
afterwards. Sequences have at most 3 moves, so this does not test the next activation. No (3,3,2) test is possible
without a counterexample to Borodin–Kostochka.

---

## A–H, item by item

**A. Lemmas 4–7 under size-first.** Could not break.
* Lemma 4 preamble: the paper's secondary minimisation (degree of the special vertex in its part) is only the
  choice of a part where the uncoloured vertex has exactly r_j neighbours; by counting it has that in two parts.
* 4(1): competitor = u uncoloured, v coloured along a shortest path in the same part. All three sizes unchanged,
  σ drops by at least 1 (checked with and without u ~ v, and for r_j = 2). Brooks gives K4 or an odd cycle.
* 4(2): the moved partition has the same sizes and σ (checked for K4, triangle, long cycle, mover adjacent or not
  to the uncoloured vertex), so 4(1) applies in it. This is the only other use of minimality in section 2.
* 4(3), (4), (5): colourings and degree counts. Lemma 5: colourings of H only. Lemma 6(b): one more colouring
  (v moved to the third part, a K4 vertex into v's part); checked with the third part being P3 and being a 3-part.
* r_i ≥ 3 for both parts: not used in 5(a), 5(b), 6(a), 6(b) (see finding 6).
* Lemma 7 is not needed (conclusions are cliques at one time). Lemma 8 is not needed with three parts.

**B. Proposition L9.** Could not break the conclusion; finding 1 for the path case.
* Two sends into one part reach one club, in a 3-part and in P3 alike (the later mover is adjacent to the earlier
  one and all its neighbours in the target part are in its new component). Any two P3-sends of one club therefore
  hit the same club.
* 3-part partner: Claims 1–5 need Lemma 6(a) at d and c and 6(b) at d, b, c, always with X active and any member
  of the K4 as "u" (every member is critical in the active part). H = G[P_0 ∪ P_1 ∪ uncoloured] has chromatic
  number 7. K7 at time c. Correct. The count on Y is not needed (finding 5).
* K2 partner: if the later send were the third entry the sequence would stop, so the two sends are e1, e2. At d
  and b the club's component is {e1, β}, at c it is {e1, e2}; each is a whole K2 component of P3 at that time.
  I re-proved Claims 2, 3, 5 directly (swap u into P3 for the K2 vertex, count its neighbours in P_0). K6. Correct,
  also when the arrival at X is the vertex that left the triangle.
* Path partner: finding 1.
* The start convention changes nothing: the initial vertex plays the paper's "last vertex moved before the
  sequence".

**C. D4 and 000.** Derived independently; agree. D4 needs at most one activation of X between the two sends; that
is automatic (two would make the second send a fourth activation with no unmoved member). 000: same part and
adjacent in the final triangle gives K4-mates at the earlier entry (the later entrant is unmoved, so it is not the
arrival, also not the initial vertex), so one club sends three times, against D4.

**D. Start convention and rules.** Could not break.
* Available always: profile at least (3,3,2), degree at most 9, so exactly 3 in a 3-part; Lemma 4(1) gives a K4.
* It only removes sequences; the first K4 has three unmoved members like any other, so the exhaustion counts agree.
* Every non-exhausted active component has a legal move for the vertex the rules name: unmoved K4 member has
  (3,3,·) or (3,4,2); unmoved cycle vertex has exactly 3 in some 3-part; under canonical exit the latest entrant
  has exactly one unmoved cycle-neighbour until the club is exhausted (two at a fresh cycle, where C′ chooses).
* The table's rules apply to different active components or are nested priorities. No two demand different moves;
  none forbids all moves. FE in its general form (`K2_CLUB_LEMMA9P.md` §3.3) is not in the table; with S3F first it
  survives only as the order of P3 targets. Nothing I read (L9, K2X inputs) uses more than that.
* Entered components of P3 are even paths (K2 or L ≥ 4), all unmoved before the first entry.

**E. Lemma λ.** Could not break (finding 7).

**F. Departed originals and GF.** Finding 2 (one clause false as stated, code right), finding 3 (GF vacuous).

**G. Tie closure and virtual moves.** Could not break for partition-level facts (finding 4). No history-dependent
fact is applied in a tie or virtual partition by the code I read.

**H. Lemma 6(a), K2X §9(f).** Correct as stated and proved. It needs only an admissible partition, G not
8-colourable and at most 4 neighbours of u in that part (automatic for any uncoloured vertex).

---

## What I read

* **Line by line:** the paper's section 2 in `/tmp/cr/cr.txt` lines 112–606 (Definitions 1–8, Lemmas 4–9,
  Theorem 3), with page 9 of the PDF compared against the text; `docs/archive/LEMMA9_AUDIT.md` (all, both versions of the
  path bullet); `K2X.md` §1, §2, §8, §9(f), (g); `SIZE_FIRST.md`; `K6_REDUCTION.md`; `CANONICAL.md` start
  convention, §1, §2, §14 rule C′; `K2_CLUB_LEMMA9P.md` §3.1–§4.2; `k2x.py` lines 1–32, 55–80, 129–164, 203–316,
  374–396; `hist.py` header, `state`, `views`, `active_facts`, `tie_fact`, `six_a`, the `vm_*` functions.
* **Skimmed:** `K2X.md` §3–§7, §9(h)–(j) (the K5 step of (j) checked, the rest not); `CANONICAL.md` §3–§13;
  `hist.py` `view_violations`, `sigma_violations`, `nogood_lits`, `tf_lits`; `k2x.py` `instances` and the club
  options; the README files of `research/swap` and `research/swap/hist`.
* **Not read:** the 189-case enumeration as such (whether a coincidence is missing), the logs other than the head of
  `k2x_do.log`, `xch.py`, `twinall`, `scen.py`, the self-tests, earlier referee reports, `REPORT6_T.md`, Theorem T′
  and its chain, the reducibility catalogue.

## Verdict

I could not break A, B (conclusion), C, D, E, G or H, and F only in its wording. A and B got the most effort: every
use of minimality in the paper's Lemma 4 was recomputed for the size-first potential, each of the five claims of
Lemma 9 was re-derived for a 3-part partner and for a K2 partner with the hypotheses of Lemma 6 checked at each of
the three times, and all mate pairs in the path case were enumerated, which is where the one false step was found.
C was derived from scratch and matches. D, E, G, H are short arguments that I re-derived and compared with the
code where there is code. What remains weak is not in these inputs: nothing here can be tested on a real (3,3,2)
instance, my one dynamic test is in a (3,2) analogue with sequences of at most three moves, and I did not check the
nogood machinery, the completeness of the 189 cases, or the hand splits of K2X §9(h)–(j). Two texts need repair
before anyone relies on them: the path-club bullet of Proposition L9 (parity and the inner-vertex argument are both
needed) and the departed-originals sentence of K2X §8(d).
