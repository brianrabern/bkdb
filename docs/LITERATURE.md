# Literature check: what is known, what would be new (2026-12-20)

Made by the author from arXiv abstracts, search-engine extracts and machine summaries of the PDFs, not from a
line-by-line reading of the papers. Statements about papers below are paraphrases of those summaries; each
should be checked against the paper before it goes into a manuscript. "Not found" means not found in about
ten searches, which is weak evidence of absence.

## 1. The clique bound

| Δ | Known clique in every graph with χ ≥ Δ | Source |
| --- | --- | --- |
| all Δ ≥ 7 | ⌊(Δ+1)/2⌋ | Borodin–Kostochka 1977 |
| Δ ≥ 10 | ⌊(2Δ+1)/3⌋ | Mozhan 1983 (as quoted in Cranston–Rabern) |
| all | Δ − 28 | Kostochka |
| Δ ≥ 31 | Δ − 3 | Mozhan, thesis |
| all Δ | Δ − 3 if Δ ≡ 1 (mod 3), else Δ − 4 | Cranston–Rabern, arXiv 1305.3526, Theorem 3 (parts r_i ∈ {3, 4}) |
| Δ ≥ 13 | Δ − 3 | Cranston–Rabern, Theorem 1 |
| **Δ = 9** | **K5** | Borodin–Kostochka; also Cranston–Rabern Theorem 3 (Δ − 4) |

* Cranston–Rabern state as **Conjecture 1** of that paper that every graph with χ ≥ Δ contains K_{Δ−3}, and say
  it is open only for Δ ∈ {6, 8, 9, 11, 12}.
* Galindo–McDonald, "On graphs with chromatic number and maximum degree both equal to nine" (arXiv 2408.12693,
  2024), introduction: with χ = Δ = 9 a K5 is known (Borodin–Kostochka), and a K4 all of whose vertices have
  degree Δ (Cranston–Rabern). No K6.
* A Waterloo thesis of about 2025 ("On the relation among the maximum degree, the chromatic number and the clique
  number") still lists Cranston–Rabern 2015 as the best result for small Δ. MacDonald's thesis (Waterloo 2020,
  with Haxell) and Haxell–MacDonald treat χ = Δ − t for large Δ.
* Large Δ: Reed (Δ ≥ 10^14); Liu–Sun–Wang–Zeng (arXiv 2603.16670): Δ ≥ 5.3 × 10^6 as the abstract read on
  20 December 2026 (an earlier entry here said 5 × 10^9); a preprint of late 2026 (arXiv 2611.05423, one author,
  computer-assisted, not refereed) claims Δ ≥ 750. None of these touches Δ = 9.
* Not found: any K6 at Δ = 9, any K_{Δ−3} at Δ = 11 or 12, any use of a part with r = 2 in a Mozhan partition
  for this purpose.

**So the claim of this repository, χ ≥ Δ = 9 ⇒ K6, is the Δ = 9 case of Cranston–Rabern's Conjecture 1 and, as far
as this check goes, is not in the literature.** It is also Mozhan's bound ⌊(2Δ+1)/3⌋ extended from Δ ≥ 10 to
Δ = 9. Why 9 is the first hard case is visible in Theorem 3: Δ − 1 = 8 is not a sum of 3s and 4s with a K_{Δ−3}
outcome; it needs a part with r = 2, which their definition excludes (r_i ≥ 3).

## 2. The method, against Cranston–Rabern §2 and Rabern's partition papers

| Ingredient here | In the literature | New here? |
| --- | --- | --- |
| Mozhan partition with a designated vertex, moves, clubs, "joined", Lemmas 4–9 | Cranston–Rabern §2, for r_i ≥ 3; minimises σ, then d_j(v) − r_j; sequence rules: each vertex moves once, spread ≤ 2, consecutive active components not joined | the framework is theirs |
| A part with r = 2 (odd cycles as active components, path clubs) | excluded by their Definition 1 | yes, as far as found |
| Size-first potential (|P3| maximum, then σ) | their potential has no size term; Rabern's partition theorem (arXiv 1202.5855, Theorem 2.1, allows r_i ≥ 2) minimises Σ(‖G[V_i]‖ − r_i|V_i|), which weights sizes but does not make a part maximum | yes, as far as found |
| Lemma 6(a) as a pure colouring statement | their Lemma 6(a) (u with ≥ 2 neighbours in S_t is joined to S_t) follows from it when d ≤ r + 1 | a restatement; the Lean proof is new |
| Lemma 9 (a club is active at most 3 times, or a vertex moves twice, or consecutive actives are joined) | theirs | used as is for 3-part receivers (`LEMMA9_AUDIT.md`) |
| End of the proof (an unmoved vertex that cannot move; clubs pairwise joined; clique of size Δ − r_i) | their proof of Theorem 3, with Lemma 8 (transitivity of joined) | `K6_REDUCTION.md` follows it with (3,3,2) |
| Destroying non-complete components by a swap at the first re-entry | Rabern, arXiv 1102.1169 and thesis §3.2 | his idea, ported to Mozhan partitions (`research/swap/README.md`) |
| Pairing, Parity Lemma, canonical exit, rule C′, Theorem T′ | not found | yes |
| Count entrants; Witness Lemma (Lemma S / Proposition D); homed/paired; Lemma H6; the sender statement | not found | yes |

Their two further guidelines (never move from a club to a joined club; prefer a clubhouse already used) are not
our rules; ours are S3F, the K2 preference, canonical exit and C′. Nothing found says these conflict, but the
compatibility argument is ours alone (`LEMMA9_AUDIT.md` §5).

## 3. The static lemmas (d1-choosable joins): not new

Cranston–Rabern, arXiv 1203.5380 (classification of d1-choosable joins; an induced d1-choosable subgraph cannot
occur in a vertex-critical graph with χ = Δ):
* Lemma 3.3: for t ≥ 4, K_t ∨ B is d1-choosable unless B is almost complete, or t = 4 and B is E3 or a claw, or
  t = 5 and B = E3. **This gives our "a K4 has at most 3 common neighbours, pairwise non-adjacent" (with ω ≤ 5).**
* Lemma 3.10 (as summarised): K3 ∨ B is d1-choosable unless B is almost complete, or B is K_t + K_{|B|−t},
  K_1 + K_t + K_{|B|−t−1} or E3 + K_{|B|−3}, or |B| ≤ 5 and B = E3 ∨ K_{|B|−3}. **This gives our "a triangle has at
  most 5 common neighbours" and more:** with ω(B) ≤ 2 and |B| = 5 only K1 + 2K2 and E3 + K2 remain, whereas our
  catalogue computation also left E5. So our computed statement is weaker than the published one (the catalogue
  holds d1-AT graphs, a sufficient condition only). `docs/K2_HAND.md` §5 should cite the lemma, not the
  computation.
* The same paper shows Borodin–Kostochka equivalent to: every graph with χ = Δ = 9 contains K3 ∨ E6 as a
  subgraph; and that a minimum counterexample contains no K4 ∨ E_{Δ−4} and (apart from three small exceptional
  graphs) no K3 ∨ E_{Δ−3}. These concern counterexamples to the full conjecture and neither imply nor
  contradict a K6.

## 4. Consistency with known examples

No graph with χ = Δ = 9 and ω ≤ 5 is known (one would refute Borodin–Kostochka), so there is no instance to
test the theorem on; the nearest examples (Δ ≤ 8, such as C5[K3] with χ = Δ = 8 and ω = 6) lie outside it. The
must-fail tests in `docs/STATUS.md` were found to have no power against the path-club part.

## 5. Open items of this check

1. Read Mozhan 1983 (in Russian) or a reliable account for the exact hypothesis Δ ≥ 10 and whether his method
   stops at 9 for the same reason (a part with r = 2).
2. Read Cranston–Rabern §2 and §3 line by line against `LEMMA9_AUDIT.md` (done once by the author from the PDF,
   by no one else).
3. Done 2026-12-20 (from a second summary of the PDF): Rabern 1202.5855 Theorem 2.1 outcome (1) is as used in
   `docs/K6_REDUCTION.md` §3: Q on d + 1 = 9 vertices splits into cliques of sizes 4, 3, 2; at least 2, 1, 1 of
   their vertices are d-movable (degree d in G); every d-movable vertex is universal in Q. So F1 with two
   universal vertices outside it is a K6. The step is correct as written, given the statement.
4. Ask Dan Cranston whether the Δ = 9 case of their Conjecture 1 has been claimed.

Sources: arXiv 1305.3526, 1203.5380, 1202.5855, 1102.1169, 2408.12693, 2603.16670; Waterloo theses
hdl.handle.net/10012/17820 and uwspace bitstream bb360b51; sciencedirect S0012365X22003879 (Haxell–MacDonald).

## 6. Cross-check by computation (2026-12-20)

`research/litcheck/at.py` (Alon–Tarsi, all orientations): K3 ∨ P4 and K4 ∨ E4 are d1-AT, hence d1-choosable;
K4 ∨ E3 and K3 ∨ K_{1,3} are not d1-AT. This agrees with the classification as summarised in §3 (the last two
are among its exceptions), and confirms the two uses in `docs/K6_REDUCTION.md` §4(b), §5 (induced K3 ∨ P4).
