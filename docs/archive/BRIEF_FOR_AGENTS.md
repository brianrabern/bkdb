# Brief for proof-search agents: Borodin–Kostochka at Δ = 9 (21 December 2026)

**Read `docs/archive/PROOF_SKELETON.md` first.** It states the two open goals exactly (Goal A: an 8-clique; Goal B: no 8-clique), the legal moves, and what counts as progress. This brief gives the Lean statements and the history.

For Chris's agents and anyone else working on `brianrabern/bkdb`. It says what is proved, gives the open
targets as exact Lean statements, lists the lemmas already available with their names, lists the approaches
that have been tried and stop (with the reason each stops), and ends with one new proposal (§6).

Rule of this repository: *proved* means a complete Lean proof, kernel-checked, no `sorry`, axioms only
`propext`, `Classical.choice`, `Quot.sound`. Everything else below is labelled *argued*, *computed*, or
*conjecture*.

Toolchain for everything here: Lean 4.37.0, Mathlib v4.37.0 (`b19a33db`), package `proofs/k7-minimum`
(library `Seven`, which carries the frozen `BK9` library). Our additions build on it by copying
`proofs/k7-minimum-additions/Eight.lean` to `Seven/Eight.lean` and `Hall.lean` to `Seven/Hall.lean`.

## 1. What is proved (Lean)

| Result | Where | Name |
| --- | --- | --- |
| Δ ≤ 9 and no K6 ⇒ 8-colourable, every order | `proofs/k6-free` | `BK9.K6Free.colorable_of_cliqueFree_six` |
| A counterexample of fewest vertices has a 7-clique | `proofs/k7-minimum` | `BK9.Reverse.minimum_seven` |
| The conjecture ⇔ two exclusions | `proofs/k7-minimum` | `BK9.Reverse.remaining : Statement ↔ Excludes 7 ∧ Excludes 8` |
| Fewest vertices: outside vertex has ≤ 1 neighbour in an 8-clique (Cranston–Rabern Cor. 2.11 at Δ = 9) | `proofs/k8-disjoint-six`; second proof in `k7-minimum-additions` | `ChildMinimal.degIn_eight_le_one`; `Eight.le_one_of_eight` |
| Fewest vertices: distinct 8-cliques are disjoint | same | `ChildMinimal.eight_disjoint`; `Eight.eight_cliques_disjoint` |
| Fewest vertices: every 8-clique has a disjoint 6-clique | `proofs/k8-disjoint-six` | `BK9.disjoint_six_of_minimum_order` |
| Fewest vertices then most edges: a 7-clique of degree-9 vertices, inside an 8-clique or with every outside vertex having ≤ 3 neighbours in it | `proofs/k7-edge-maximum` | `BK9.high_seven_of_max_edges` |
| Δ ≤ D, no K_D, D ≥ 9 ⇒ n ≤ (D − 1)·α | `proofs/sharp-independence` | `BK9.sharp_independence` |
| Normal form: above any minimum counterexample there is one whose vertices of degree ≤ 8 are pairwise adjacent and number ≤ 7 | `k7-minimum-additions` | `Eight.exists_nearly_regular` |

Conditional packages (hypotheses printed and read, not compared with the papers): `degree-six-branching`
(hypothesis `KostochkaYanceySix`), `fractional-colouring` (hypothesis `MinimalSeparation`).

## 2. The two open statements, exactly

```lean
-- proofs/k7-minimum/Seven/Minimum.lean
def Excludes (k : ℕ) : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (F : SimpleGraph W)
    [DecidableRel F.Adj], Minimum F → F.CliqueFree (k+1) → F.CliqueFree k
```

* **`Excludes 8`**: a counterexample of fewest vertices has no 8-clique.
* **`Excludes 7`**: a counterexample of fewest vertices with no 8-clique has no 7-clique (and it has one by
  `minimum_seven`, so this says: largest clique 7 is impossible).

`remaining` turns the pair into `Statement`. Nothing else is needed.

## 3. Intermediate targets (none proved)

All in the namespace and with the variables of `Eight.lean`
(`{V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]`).

```lean
-- T7. The seventh rung of the exterior ladder. disjoint_six gives 6.
theorem exterior_seven (g : Minimum G) {Q : Finset V} (hQ : G.IsNClique 8 Q) :
    ∃ S : Finset V, G.IsNClique 7 S ∧ Disjoint S Q

-- T7'. Enough for T7, by Eight.exterior_seven_or_colorable: for ONE pair of disjoint edges of Q,
-- the graph without them is still not 8-colourable.
theorem two_edges_needed (g : Minimum G) {Q : Finset V} (hQ : G.IsNClique 8 Q) :
    ∃ q₁ ∈ Q, ∃ q₂ ∈ Q, ∃ q₃ ∈ Q, ∃ q₄ ∈ Q, q₁ ≠ q₂ ∧ q₃ ≠ q₄ ∧ q₁ ≠ q₃ ∧ q₁ ≠ q₄ ∧ q₂ ≠ q₃ ∧ q₂ ≠ q₄ ∧
      ∃ (G' : SimpleGraph V) (_ : DecidableRel G'.Adj), G' ≤ G ∧ ¬ G'.Adj q₁ q₂ ∧ ¬ G'.Adj q₃ q₄ ∧
        ¬ G'.Colorable 8

-- T8. The eighth rung. With eight_cliques_disjoint this is "8-cliques come in pairs"; it is the
-- exterior form of Excludes 7 and is not expected to be easier.
theorem exterior_eight (g : Minimum G) {Q : Finset V} (hQ : G.IsNClique 8 Q) :
    ∃ S : Finset V, G.IsNClique 8 S ∧ Disjoint S Q

-- T9. The top rung is a contradiction, since G has no 9-clique: this IS Excludes 8.
```

Warning on T7': in an edge-critical counterexample it is false (removing any edge makes the graph
colourable), so T7' can only be used after fixing a tie-break that is not "fewest edges". With "most
edges" (the mule normalisation of `k7-edge-maximum`) it is open.

```lean
-- N. Normal-form target, equivalent to the conjecture (not weaker): in the nearly regular normal form
-- there are at least eight vertices of degree ≤ 8. Contradicts low_card_le_seven.
theorem eight_low (g : Minimum G)
    (hlow : ∀ u v, u ≠ v → G.degree u ≤ 8 → G.degree v ≤ 8 → G.Adj u v) :
    8 ≤ (Finset.univ.filter fun v => G.degree v ≤ 8).card
```

## 4. Lemmas available now (all Lean, all for `g : Minimum G`)

From `proofs/k7-minimum` (`BK9.Reverse`):

* `Minimum.crit : Crit G 8 univ`; `Minimum.childMinimal`.
* `ChildMinimal.colOn_of_le (hG) (G') [DecidableRel G'.Adj] (hle) {R} (hR : R ≠ univ)
  (hdeg : ∀ v ∈ R, degIn G' R v ≤ 9) (hK : ∀ K ⊆ R, ¬ G'.IsNClique 9 K) : ColOn G' R 8`.
  This is the workhorse: any graph on a proper subset, with edges added, is 8-colourable as long as degrees
  inside stay ≤ 9 and no 9-clique appears.

From `proofs/k7-minimum-additions/Eight.lean` (`BK9.Reverse.Eight`), statements abridged; see the file:

| Name | Statement |
| --- | --- |
| `le_one_of_eight` | `x ∉ Q`, Q an 8-clique ⇒ `(Q.filter (G.Adj x)).card ≤ 1` |
| `eight_cliques_disjoint` | distinct 8-cliques are disjoint |
| `low_unique` | at most one vertex of an 8-clique has exactly one outside neighbour |
| `eight_le_degree` | every degree is 8 or 9 |
| `clique_meets_eight` | a clique with a vertex in Q and a vertex outside Q has ≤ 3 vertices |
| `seven_inside_or_disjoint` | a 7-clique is inside Q or disjoint from Q |
| `minimum_of_le` | `G' ≤ G`, `¬ G'.Colorable 8` ⇒ `Minimum G'` |
| `add_low_edge` | joining two non-adjacent vertices of degree ≤ 8 gives another `Minimum` graph |
| `exists_nearly_regular`, `low_card_le_seven` | the normal form of §1 |
| `exterior_seven_or_colorable` | for disjoint edges q₁q₂, q₃q₄ of Q and `G' ≤ G` without them: a 7-clique of G disjoint from Q exists, or `G'.Colorable 8` |
| `two_stars`, `nine_star_set`, `nine_split` | the colouring and K9-freeness tools behind `le_one_of_eight`: join one or two outside vertices to up to two chosen vertices each |
| `k8_alternative` (`Hall.lean`, `BK9.Attach`) | if a colouring of G − Q does not extend to Q, then some colour is seen by all eight vertices of Q, or seven of them see the same two colours |

Closure rule (argued from `minimum_of_le` and `add_low_edge`): if G − ab − cd is not 8-colourable, then
G − ab − cd + ac + bd is again a minimum counterexample.

## 5. What has been tried and where each attempt stops

The picture after `le_one_of_eight`: an 8-clique Q has contact set N of at most 16 outside vertices, in
disjoint pairs O(q), one pair per vertex q of Q. A colouring of G − Q fails to extend exactly when
(A) one colour appears in every pair, or (B) seven pairs show the same two colours (`k8_alternative`).

| # | Attempt | Why it stops |
| --- | --- | --- |
| 1 | Delete Q, add edges inside N to exclude (A) and (B) | Each contact of degree 9 can take one new edge, so the added edges form a matching M. Pairs + M is a bipartite graph; one side T of a 2-colouring gives "T colour a, N − T colour b", which is pattern (B). Works only with a cross edge between pairs or a degree-8 contact, and not in all of those cases. |
| 2 | Replace Q by ≤ 7 new vertices | Fails against N monochromatic. |
| 3 | Colour the exterior with eight colours so that it extends | Is the conjecture itself. |
| 4 | Same-order graphs that violate a structure theorem are colourable; transfer the colouring | Gives only defective colourings of G. |
| 5 | Re-pair the contacts (swap ends of two contact edges) | New graph has the same obstruction. |
| 6 | Kempe chains from a contact | One unit of slack at every vertex; chains close up. |
| 7 | Lower "≤ 3 contacts" at a 7-clique by the two-star method | Needs two spare places; a 7-clique contact has one. |
| 8 | Fractional colouring | Same transversal obstruction as #1. |
| 9 | Exterior ladder (a k-clique outside every 8-clique, k = 6, 7, 8, 9) | Rung 8 is `Excludes 7` in exterior form; rung 7 needs the 7-clique exchange proof rerun with Q fixed. |
| 10 | Count vertices of degree 8 | "At least eight" is equivalent to the conjecture. The 15-vertex example (5-cycle of triangles, eight colours) is critical and 8-regular, so no general counting argument exists; the number 9 must be used. |
| 11 | Clique bundles (several 8-cliques sharing contacts), SAT search | No bundle with 10 or 11 outside vertices; 12 undecided in six sub-cases. Off the critical path. |

Common cause of 1–8: every reduction keeps the hypothesis "Δ ≤ 9, no K9" for the smaller graph, and that
hypothesis gives exactly one unit of slack per boundary vertex and no way to name a colour. Details:
`docs/TOWARD_BK9.md` §25(d), §27, §28.

## 6. Proposal: strengthen the induction so that colours can be named (conjecture; `TOWARD_BK9.md` §29)

**Named-colours conjecture (NC).** Let G have maximum degree ≤ 9 and no K9. Let c be a proper partial
8-colouring of vertices of degree ≤ 8 (adjacent vertices in its domain get different values). Then G has a
proper 8-colouring φ with φ(v) ≠ c(v) for every v in the domain of c.

With c empty this is the conjecture. In list terms: lists are {1..8} at vertices of degree 9 and
{1..8} − c(v) at chosen vertices of degree ≤ 8, so every list has size ≥ d(v) − 1. That is a special
class of the d₁-list assignments of Cranston–Rabern.

```lean
def NamedColours : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v ≤ 9) → G.CliqueFree 9 →
    ∀ (D : Finset V) (c : V → Fin 8), (∀ v ∈ D, G.degree v ≤ 8) →
      (∀ u ∈ D, ∀ v ∈ D, G.Adj u v → c u ≠ c v) →
      ∃ φ : G.Coloring (Fin 8), ∀ v ∈ D, φ v ≠ c v
```

Facts (argued unless marked):

1. **Trivial when c extends.** If c is the restriction of a proper 8-colouring ĉ of G, take φ = σ ∘ ĉ for a
   permutation σ without fixed points. So NC only has content when c does not extend.
2. **d₁-reducibility carries over.** If H is an induced d₁-choosable subgraph of G, colour G − H (a smaller
   instance with c restricted) and extend: each v in H keeps ≥ d_H(v) − 1 colours. So a minimum
   counterexample to NC has no induced d₁-choosable subgraph, exactly as for the conjecture.
3. **Absorption.** Let S ⊆ V with a proper colouring ψ of G[S] that avoids c on S. Suppose every outside
   vertex x with a neighbour in S sees one ψ-colour k(x) there, c(x) is undefined or equal to k(x), and for
   each k the vertices with c = k or k(x) = k outside S are pairwise non-adjacent. Then extending c by
   x ↦ k(x) gives an instance on G − S (x has lost a neighbour, so it has degree ≤ 8), and any solution of
   it, with ψ on S, solves (G, c).
4. **The wall case is absorbed.** For an 8-clique Q with ≤ 1 contact edge per outside vertex, ψ any
   bijection Q → {1..8}: absorption applies as soon as the two contacts of each q are non-adjacent and
   carry no conflicting forbidden colour. Cross edges between different pairs do not matter. This is
   attempt #1's obstruction case, done in one line, because q may now be given a *named* colour that its
   contacts are forbidden to use.
5. **Sharp in two directions (computed, exact):** (i) several forbidden colours per vertex within the
   slack 9 − d(v) fails: a centre with 8 leaves, leaf j allowed only colour j, has maximum degree 8 and no
   colouring. (ii) Classes that are not independent fail: forbid colour 1 at every vertex of the 15-vertex
   8-regular graph with χ = 8.
6. **Search for a counterexample (computed):** every admissible c was checked by SAT on small tight graphs
   (random necklaces of two to five 8-cliques with up to two contact edges per vertex, K9 − e and
   K7 ∨ E3 gadgets, 5-cycle blow-ups, orders 15–40; about 200 graphs decided, 8 undecided in the time
   limit). No counterexample; counts in `TOWARD_BK9.md` §29(e).
   This is weak evidence: the graphs are small.

**Update, same evening (`TOWARD_BK9.md` §30).**

* Fact 4 is now Lean, as conditional theorems in `proofs/k7-minimum-additions/Named.lean`
  (`BK9.Reverse.Named`): `absorb_eight`, `adjacent_contacts`
  (`Minimum G → NamedBelow (card V) → ∀ 8-clique Q, ∃ q ∈ Q with two adjacent outside neighbours`), and for the
  matched variant of task D `no_eight_of_matched` (`Minimum G → MatchedBelow (card V) → G.CliqueFree 8`).
* Exhaustive search (`research/named_colours/nc_small.py`): no counterexample to NC on at most 11 vertices,
  none to the matched variant on at most 10.
* Brooks' theorem for these lists has the same obstruction (complete graph, no forbidden colour) for palettes
  of at least three colours: argued, and checked on all connected graphs with at most 6 vertices. So the
  Lovász partition gives NC for K5-free graphs. **Next Lean target, ahead of task B:** this list version of
  Brooks' theorem; `tight_clique` in `proofs/k6-free/BK9/Partition.lean` is the place it enters.

**Update, late evening (`TOWARD_BK9.md` §31).** The list version of Brooks' theorem is in Lean
(`BK9.NamedBrooks.named_brooks`, `proofs/k7-minimum-additions/NamedBrooks.lean`), and with it
`named_of_cliqueFree_five`: **NC holds for graphs with no 5-clique**, unconditionally. Task B (NC for
K6-free graphs) is now: rerun `proofs/k6-free` with `Crit.clique_of_degIn_le` replaced by `named_brooks`
(its hypotheses are stated for a connected set with lists, see the file) and every degree count taken with
the forbidden colour as a fixed neighbour. For the matched variant a three-colour part is not safe
(§31(d)): Brooks fails there for two triangles joined by an edge.

**Verdict, night of 21 December (`TOWARD_BK9.md` §32). Read this before spending time on task B.**
Task B is withdrawn. The deep lemma `MatchingTheorem` cannot take a forbidden colour as a neighbour (three
encodings tried; each breaks "removable vertices have degree at most 6" or "at most one high neighbour"), so
NC for K6-free graphs needs a list version of the hypergraph lemma, not a port of the top level. On the
instances an 8-clique produces, the named-colours ladder is the exterior ladder of §3 (T7, T8, T9), and
absorption fails for 8-cliques linked through common outside neighbours. What is proved and reusable:
`named_brooks`, `named_of_cliqueFree_five`, `exterior_five` (a 5-clique outside an 8-clique at every order).
The only open rung below the two boxes is T7.

What NC does **not** give: a proof. It moves the difficulty from "an 8-clique with independent contacts"
to "an 8-clique whose contacts already carry forbidden colours from an earlier absorption" (two 8-cliques
sharing contacts in a pattern that is not a partial matching). Whether that is easier is open.

Tasks, in order of value:

* **A. Try to kill NC.** A counterexample ends the idea cheaply. Search larger tight graphs: Δ ≤ 9, χ = 8,
  many forced equalities (K7 ∨ E3, K9 − e), c chosen adversarially. The check is one ∃∀ SAT query per
  graph; our script is `research/named_colours/nc_search.py`.
* **B. Redo the 6-clique theorem for NC.** Statement: `NamedColours` restricted to `G.CliqueFree 6`. In
  the exchange proof the forbidden colour of a vertex acts as one more neighbour that never moves, and
  the vertex has degree ≤ 8, so every degree count has the same total. If the proof survives, the
  machinery is compatible with NC and the 7-clique proof is the next test.
* **C. Under NC as induction hypothesis, classify the 8-cliques that cannot be absorbed** (fact 4 fails):
  some q whose two contacts are adjacent, or whose contacts carry two different forbidden colours.
* **D. Decide the variant "classes of c induce a matching"** (computed: no counterexample found, many
  cases undecided). If true it absorbs every 8-clique, including those with adjacent contacts.

### Update, 21 December 16:40 PST: a side job that is finite

`TOWARD_BK9.md` §33. A counterexample contains, through every vertex, an 8-critical subgraph with degrees 7
and 8 that is not complete and can be taken irregular (Rabern, arXiv 1209.3646, Thm 4.4; `Drop.lean`). The only
such graph anyone knows is C5[K3], which is regular, and which is now excluded from a minimum counterexample
(argued; computed). Settled: no other on ≤ 15 vertices. **Job:** order 16 (the case with a K7 was running; the
case with neither K7 nor C5 ∨ K4 is open), then 17. An irregular example would be a new graph and would end
this line; none found is evidence, not proof. Scripts: `research/eight_mules/`.

### Update, 21 December 17:10 PST: a test to run on every proposed argument

`TOWARD_BK9.md` §34. Replace 9 by 8 (and 8 colours by 7) in the argument and run it on C5[K3]; replace 9 by 7
and run it on the blow-up of C5 with clique sizes 3, 2, 3, 2, 3. Those graphs exist, so if every step still
goes through, the argument has a hole. Partition, exchange and absorption arguments pass through unchanged,
which is why they stop at K7. Wanted: a step that counts over more than the boundary of a clique.

### Update, 21 December 20:00 PST: a toy case of the 8-clique box

`TOWARD_BK9.md` §36. T(K): a vertex-critical graph of maximum degree ≤ K with the edge-addition condition has
no (K−1)-clique whose outside vertices each see at most one clique vertex. T(9) gives `Excludes 8`. T(5) is a
four-colour statement about a 4-clique with at most eight contacts; no counterexample on up to 14 vertices
(`research/eight_mules/ladder.py`, `CLOSURE=1`). **Job:** extend the search at K = 5 and 6; try to prove T(5)
by an argument that does not use the number 5.

### Update, 22 December 02:10 PST: a short lemma to formalise and to build on

`TOWARD_BK9.md` §38. Minimum G, 8-clique Q. If T is an independent set of contacts, at most one per vertex of
Q, covering at least seven vertices of Q, then G − Q − T is not 6-colourable (colour T with two colours, the
rest with six, apply `k8_alternative`). Such a T exists (the contacts of the colour missing on Q − q in a
colouring of G − q). **Done in Lean (two-contact form):** `outside_not_six`, `outside_minus_two_not_six` in `proofs/k7-minimum-additions/Outside.lean` (§39). **Jobs:** (1) Lean for the form of §38(b) that removes a whole independent set of contacts. (2) Use it: the outside of an
8-clique holds a 7-critical graph that avoids T; show it is a 7-clique, or that it cannot coexist with the
contacts' degrees.

## 7. Priority and literature (see `docs/LITERATURE.md` §7)

* K6 at Δ = 9 is the Δ = 9 case of Cranston–Rabern's Conjecture 1 (K_{Δ−3}), which that paper lists as open
  for Δ ∈ {6, 8, 9, 11, 12}. Sources read through 2026 still give K5 as the known clique at Δ = 9. No claim
  of K6 found.
* `sharp_independence` is implied for D ≥ 11 by a November 2026 preprint (Hou–Wang, arXiv 2611.27126,
  Theorem 4); at D = 9 and 10 that theorem gives a weaker bound. So the new part is D ∈ {9, 10}.
