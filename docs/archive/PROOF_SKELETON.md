# The proof skeleton for Borodin–Kostochka at maximum degree 9

**Route 2** (two 4-colourable sides, from Chris's candidate A353 v2) is in `docs/archive/PROOF_SKELETON_SPLIT.md`.
This page is route 1: split on the largest clique.

This page is the single statement of what is proved, what is open, and what counts as progress.
Every line is either justified by the lines it cites, or machine-checked in Lean, or marked **open**.
There are exactly two open lines: 6.4 and 7.4.

The skeleton itself is a Lean theorem: `statement_iff_goals : Statement ↔ GoalA ∧ GoalB`
(`proofs/k7-minimum-additions/Skeleton.lean`; Konigsberg `25cb255`, run 51127519832; 5 theorems audited).
It was read by an independent referee on 22 December 2026; the wording below includes the referee's fixes.

## Definitions

- *Graph*: finite, simple, undirected.
- *k-clique*: k pairwise adjacent vertices.
- *k-colouring*: a map from the vertices to k colours such that adjacent vertices get different colours.
- H(G): every vertex of G has at most 9 neighbours, and G has no 9-clique.
- For a set Q of vertices and a colouring c of G − Q: a vertex q of Q *sees* a colour if some neighbour of q
  outside Q has that colour.

Heredity: if H(G) holds and G′ is obtained from G by deleting vertices, then H(G′) holds.

## Claim

For every graph G: if H(G), then G has an 8-colouring. *(Lean: `Statement`)*

## Proof

1. Suppose not. Then some graph satisfies H and has no 8-colouring.
2. Choose such a graph G with the least number of vertices. *(least number principle)*
3. So: (a) H(G); (b) G has no 8-colouring; (c) every graph with fewer vertices than G that satisfies H has an
   8-colouring. *(by 2; Lean: `Minimum G`)*
4. G has a 7-clique. *(Lean: `minimum_seven` in `proofs/k7-minimum`; uses 3)*
5. G has an 8-clique, or G has no 8-clique.
6. **Case A: G has an 8-clique.** Fix an 8-clique Q of G. Lines 6.1 to 6.3 hold for every 8-clique; whoever
   proves 6.4 may choose which one.
   - 6.1 G − Q has an 8-colouring. *(heredity, 3c)*
   - 6.2 Every vertex of Q has at most 2 neighbours outside Q. *(3a; Lean: `out_card_le`)*
   - 6.3 Let c be an 8-colouring of G − Q. If (i) no colour is seen by all 8 vertices of Q, and (ii) no 7
     vertices of Q see exactly the same set of 2 colours, then G has an 8-colouring.
     *(Lean: `k8_alternative`, `colorable_of_goodEight`; Hall's theorem and 6.2)*
   - 6.4 **Goal A (open).** Some 8-colouring of G − Q satisfies (i) and (ii). *(Lean statement: `GoalA`)*
   - 6.5 G has an 8-colouring. *(6.3, 6.4)* This contradicts 3b.
7. **Case B: G has no 8-clique.** Fix a 7-clique Q of G *(one exists by 4)*. Lines 7.1 to 7.3 hold for every
   7-clique; whoever proves 7.4 may choose which one.
   - 7.1 G − Q has an 8-colouring. *(heredity, 3c)*
   - 7.2 Every vertex of Q has at most 3 neighbours outside Q. *(3a; Lean: `out_card_le_seven`)*
   - 7.3 Let c be an 8-colouring of G − Q. If (i) there are no 2 distinct colours each seen by all 7 vertices
     of Q, and (ii) no 6 vertices of Q see exactly the same set of 3 colours, then G has an 8-colouring.
     *(Lean: `k7_alternative`, `colorable_of_goodSeven`; Hall's theorem and 7.2)*
   - 7.4 **Goal B (open).** Some 8-colouring of G − Q satisfies (i) and (ii). *(Lean statement: `GoalB`)*
   - 7.5 G has an 8-colouring. *(7.3, 7.4)* This contradicts 3b.
8. Both cases of 5 lead to a contradiction. So the supposition in 1 is false. ∎

Logic: classical. Lean: Lean 4 with Mathlib; every checked theorem depends only on `propext`,
`Classical.choice`, `Quot.sound`.

## Reading the two goals

- Each goal is existential: one good colouring of G − Q, for one clique Q of the prover's choice.
- For a clique Q, each goal is equivalent to "G has an 8-colouring" (the converse of 6.3 and 7.3 is the
  pigeonhole principle). So under line 3b the *negation* of each goal is a theorem: `k8_alternative` and
  `k7_alternative` say that every 8-colouring of G − Q violates (i) or (ii). A proof of a goal is therefore
  a derivation of a contradiction from line 3 and the case assumption, and it must use 3c.
- In words, the negation of Goal A: every 8-colouring of G − Q has a colour seen by all of Q, or seven vertices
  of Q seeing the same two colours. To prove Goal A is to show that the rest of G cannot force this.
- The goals ask for nothing beyond the claim: `statement_iff_goals` is an equivalence.

## Sharper targets (each implies its goal; Lean)

Both failure patterns need one colour seen by many vertices of Q. So it is enough to spread the colours:

- **Goal A′.** Some 8-clique Q and some 8-colouring of G − Q in which every colour is seen by at most 6
  vertices of Q. Goal A′ implies Goal A (`goalA_of_spread`, from `goodEight_of_spread`).
- **Goal B′.** Some 7-clique Q and some 8-colouring of G − Q in which every colour is seen by at most 5
  vertices of Q. Goal B′ implies Goal B (`goalB_of_spread`, from `goodSeven_of_spread`).

Under line 3b these are refutable like the goals; they are targets for a derivation of a contradiction,
not weaker statements. Their use: an agent can aim at "no colour on the contacts of seven vertices of Q"
and stop reasoning about the two patterns separately.

## Legal moves for producing a colouring of G − Q

1. **Line 3c on a smaller graph.** Apply 3c to any graph that has fewer vertices than G and satisfies H. This
   includes G − Q with extra edges added, provided each vertex keeps at most 9 neighbours and no 9-clique
   appears; both conditions must be proved each time. The colouring obtained is a colouring of G − Q with
   the added edges' inequalities built in.
2. **Recolouring.** Change a given colouring of G − Q: recolour a vertex with a colour none of its neighbours
   has, or exchange two colours on a connected component of the subgraph of G − Q induced by the two colour
   classes.
   **Rotation** (generalises the exchange; argued, section 42(c) of `TOWARD_BK9.md`; Rabern, arXiv
   1209.3646 §3): for a colour a, a set A₀ of a-coloured vertices and for each z ∈ A₀ a neighbour v_z whose
   colour occurs on no other neighbour of z, with the v_z distinct, pairwise non-adjacent, and all their
   a-coloured neighbours in A₀: give each v_z colour a and each z the old colour of v_z. Unlike an exchange,
   each z chooses its own colour, so a rotation can avoid a vertex that every two-colour component contains.
3. **Any proved property of G** (below), and any choice of Q.

## Side lemmas (Lean), not on the proof line

They say what G must look like if a goal fails. Unless said otherwise, G is as in line 3.

| Case | Statement | Lean name |
| --- | --- | --- |
| A | Every vertex outside an 8-clique Q has at most one neighbour in Q | `le_one_of_eight` |
| A | Two different 8-cliques are disjoint | `eight_cliques_disjoint` |
| A | At most one vertex of Q has only one neighbour outside Q | `low_unique` |
| A | G − Q contains a 6-clique | `disjoint_six_of_minimum_order` |
| A | Let Z be a set of pairwise non-adjacent vertices outside Q that contains every outside neighbour of some q₀ ∈ Q, an outside neighbour of a second vertex of Q, and no neighbour of a third vertex of Q. Then G − Q − Z is not 7-colourable | `outside_minus_mark_not_seven` (without minimality: `not_seven_of_full_mark`) |
| A | G − Q is not 6-colourable; and for some non-adjacent x₀, x₁ outside Q, G − Q − {x₀, x₁} is not 6-colourable | `outside_not_six`, `outside_minus_two_not_six` |
| both | There is a graph G′ on the same vertices, containing G, that also satisfies line 3 and has all degrees 9 except on at most 7 pairwise adjacent vertices. Use it at line 2, before the split in line 5: G′ may have an 8-clique where G has none | `exists_nearly_regular` |
| B | For any graph that is not 8-colourable and any 7 vertices Q with at most 3 outside neighbours each: if an outside vertex x has two neighbours and two non-neighbours in Q, and some neighbour q₀ of x in Q has another outside neighbour y₀ that is not adjacent to all of Q, then G − Q − x is not 6-colourable | `not_six_of_shared_contact` |

## Case B in the frame with 7 + 1 colours (22 December, 13:45 PST; partly open)

Source: `docs/TOWARD_BK9.md` §47–48. Take a division (V_1, V_2) minimising e(V_1) + e(V_2) + 6·|V_2|.

| B | Line | By | Tag |
|---|---|---|---|
| B1 | V_2 induces a matching and G[V_1] has maximum degree ≤ 7. | `BK9.Cut.own_le` | Lean |
| B2 | With largest clique 7, G[V_1] is 7-colourable. | Brooks | quoted |
| B3 | For every end u of an edge inside V_2, G[V_1 + u] is 7-colourable. | `BK9.Cut.cross_adj`, Proposition 8 | Lean + computed + quoted |
| B4 | So there are at least two edges inside V_2; and for every choice U of one end per edge, each 8-critical subgraph of G[V_1 ∪ U] contains at least two vertices of U. | B2, B3 | argued |
| B5 | For some least division and some choice U, G[V_1 ∪ U] has no 8-critical subgraph. | | **open** (P2 and beyond) |
| B6 | Then G is 8-colourable: contradiction. | V_2 − U is independent | argued |

One degree down, with 6 + 1 colours, C5[K3] satisfies B1–B4 and fails B5 with exactly two edges inside V_2
(computed). So B5 is where a proof has to use that the degree is 9. B5 is a different open statement from
Goal B′ above; neither is known to imply the other.

## Argued, not in Lean (section 41 of `TOWARD_BK9.md`)

These are arguments on paper. By the rule of evidence they are not *proved*; a Lean proof of any of them is
progress.

- **Matchings are free.** Adding to G any set of pairwise disjoint new edges creates no 9-clique. So legal
  move 1 may add any matching between vertices that have a spare degree, with no clique check.
- **Pattern lemma (Case A, all of Q of degree 9).** Let T consist of one outside neighbour of each vertex of
  Q, and T′ of the other eight. Then T is independent, or T′ is, or for some q ∈ Q both T and T′ become
  independent after removing the neighbour of q from each. Moreover there is an 8-colouring of G − Q in which
  T (or T′) is one whole colour class on the contacts, or 7 vertices of T have one colour and the matching 7
  of T′ another.
- **Locking (Case A).** In an 8-colouring of G − Q where seven vertices of Q see exactly {a, b} and the
  eighth does not see b: each of the seven a-coloured contacts has all seven other colours among its
  neighbours in G − Q, and for every colour c other than a, b all seven lie in one component of the subgraph
  induced by colours a and c.
- **The Brooks position (Case A).** In the colourings of the pattern lemma the eight (or seven) contacts of
  one colour are locked, lie in one two-colour component for each other colour, and have their singly
  coloured neighbours pairwise joined. Two-colour exchanges alone cannot finish from here; see section 42(a).
- **Known base case.** If every vertex of G lay in an 8-clique, G would be 8-colourable (Rabern, arXiv
  1209.3646, Thm 4.3 at Δ = 9; also Haxell's bound 3Δ − 1 on the strong chromatic number). So some vertex
  lies in no 8-clique. Proposed ladder: no minimum counterexample in which the vertices outside 8-cliques
  are one vertex / an independent set / … (section 42(d)).
- **Transversal theorems (Case A; section 43).** Let W be the vertices in no 8-clique. *Theorem T:* if W is
  the union of three independent sets with shadows at most 4, 3, 2 on every 8-clique, G is 8-colourable; so
  |W| ≥ 4. *Theorem S:* if G[W] has an 8-colouring in which every colour sits on the W-neighbours of at most
  2 vertices of each 8-clique, G is 8-colourable. Both rest on quoted theorems of Haxell. They colour the
  cliques without two-colour exchanges; what is left is to find the colouring of G[W].
- **One colour class is enough (Case A; section 44(c)).** *Theorem R:* take x in an 8-clique, a neighbour w
  of x outside it, and an 8-colouring of G − xw. If the vertices outside all 8-cliques that have the colour
  of x touch at most 2 vertices of every 8-clique, G is 8-colourable. So Goal A follows from: *some x in an
  8-clique and some colouring of G − x in which the colour missing at x's clique is light, in this sense,
  outside the 8-cliques.*
- **7-cliques do not cover G (both cases; section 44(b)).** *Theorem H:* parts of at most 8 vertices, every
  vertex with at most 3 neighbours outside its part, give an 8-colouring. *Theorem U:* hence some vertex of
  G lies in no 7-clique. True at degree 9, false one degree down.
- **One reduction is not enough.** If G is 9-regular and the 16 contacts are pairwise non-adjacent, no single
  application of line 3c to "G − Q plus added edges and at most 7 new vertices" yields only good colourings.
  A proof of Goal A must combine 3c with recolouring, or use more of G.

## What counts as progress

- A Lean proof of `GoalA` or of `GoalB`.
- A statement L with a Lean proof of L and a Lean proof that L implies a goal.
- A statement L about G − Q or about smaller graphs, not mentioning extension to Q, with a Lean proof that
  line 3, the case assumption and L together imply a goal. L is then the new open line.

Not progress: further properties of G that do not come with a proved implication to a goal.

## A test every proposed argument for Goal B must pass

Lower every clique size, the degree bound and the number of colours by 1. The claim is then false: the
5-cycle with each vertex replaced by a triangle, C5[K3], has maximum degree 8, no 8-clique, largest clique 6,
and no 7-colouring (15 vertices, at most 2 per colour). It is a minimum-order counterexample at 8 (argued:
an 8-critical graph on at most 14 vertices is a join, which forces a degree above 8). Its largest clique is
two below the degree, so it has the Case B shape. An argument for Goal B whose every step survives the
lowering proves a false statement. Run the argument on C5[K3] and find the step that fails; that step is
where the number 9 is used.

For Goal A the same graph is not a test, since it has no 7-clique. The nearest example is at degree 7: the
blow-up of the 5-cycle with clique sizes 3, 2, 3, 2, 3 has a 6-clique, but there an outside vertex has three
neighbours in it, so `le_one_of_eight` already fails. That is a heuristic, not a test.
Details: `docs/TOWARD_BK9.md` §34, §40.
