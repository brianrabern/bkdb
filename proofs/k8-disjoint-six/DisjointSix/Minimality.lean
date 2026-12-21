import DisjointSix.OreReduction
import DisjointSix.HypergraphMatching
import DisjointSix.Removability
import DisjointSix.Foundations
import Mathlib.Combinatorics.Hall.Basic

/-! ## Hyper.Matching -/

section
/-!
# The matching theorem (v3 note A-020), hypergraph form

`hyperMatching : HyperMatching V`: a well-formed hypergraph that is not 5-colourable, has a
removable vertex, has all removable vertices of degree at most six, and in which no removable
vertex of degree six has two ordinary neighbours that are removable of degree six, contains an
ordinary six-clique.

Induction on the number of vertices.  A-020 §1 chooses the independent set `X` (`exists_xsel`);
the four-colour lemma A-019 §1 (`four_colour`) gives a five-clique or an `O₅` component in the
remainder.  The `O₅` case is A-019 §2 (`o5_reduction`).  The five-clique is all removable
(`k5_all_removable`); its set of contacts has at most one member (A-020 §2, `tails_card_le_one`)
and cannot have exactly one (A-020 §3, `tails_single_false`).
-/

open Finset

namespace BK9.Hyper

variable {V : Type*} [DecidableEq V]

theorem matching_aux : ∀ (n : ℕ) (E : Finset (Finset V)), (verts E).card = n → MHyp E →
    HasK6 E := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro E hn hM
    by_contra hK6
    have IH : IHyp E := fun E' hlt hM' => ih (verts E').card (hn ▸ hlt) E' rfl hM'
    obtain ⟨X, hX⟩ := exists_xsel hM
    rcases four_colour hX.ctx hX.exR with hK5 | hO5
    · obtain ⟨Q, hQc, hQ, hQr⟩ := k5_all_removable hX hK5
      have h1 := tails_card_le_one hM hK6 IH hQc hQ hQr
      have h2 := (tails_nonempty hM hQc hQ hQr).card_pos
      obtain ⟨w, hw⟩ := card_eq_one.mp (show (tails E Q).card = 1 by omega)
      exact tails_single_false hM hK6 IH hQc hQ hQr hw
    · exact o5_reduction hM hK6 IH hX hO5

/-- **The matching theorem** (A-020), with nothing assumed. -/
theorem hyperMatching : HyperMatching V := by
  intro E hwf hncol hex hdeg hmat
  exact matching_aux _ E rfl ⟨hwf, hncol, hex, hdeg, hmat⟩

end BK9.Hyper

end

/-! ## K6Free.Final -/

section
/-!
# The K₆-free theorem (v3 note A-021), with nothing assumed

`k6free_colorable_final`: a finite graph with maximum degree at most nine and no `K₆` is
8-colourable.  `k6free_colorable_finite` is the same statement with no decidability assumptions
(degree as the number of neighbours).
-/

namespace BK9.K6Free

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Theorem (A-021).**  If every vertex of the finite graph `G` has degree at most nine and `G`
has no clique on six vertices, then `G` is 8-colourable. -/
theorem k6free_colorable_final (hΔ : ∀ v, G.degree v ≤ 9) (hK : G.CliqueFree 6) :
    G.Colorable 8 :=
  k6free_colorable_of_matching (matchingTheorem_of_hyper BK9.Hyper.hyperMatching) hΔ hK

/-- The same theorem with no decidability assumptions: a graph on a finite vertex set in which
every vertex has at most nine neighbours and there is no clique on six vertices is
8-colourable. -/
theorem k6free_colorable_finite {V : Type*} [Finite V] (G : SimpleGraph V)
    (hΔ : ∀ v, (G.neighborSet v).ncard ≤ 9) (hK : G.CliqueFree 6) : G.Colorable 8 := by
  classical
  have := Fintype.ofFinite V
  refine k6free_colorable_final (G := G) (fun v => ?_) hK
  have h := hΔ v
  rwa [Set.ncard_eq_toFinset_card', Set.toFinset_card,
    SimpleGraph.card_neighborSet_eq_degree] at h

end BK9.K6Free

end

/-! ## BK9.MuleLists -/

section
/-!
# Extending 8-colourings: the list-colouring tools used in `MuleLemmas`

`Good G c R` says that `c` is a proper 8-colouring of `G[R]`; `seen G c R v` is the set of colours
on the neighbours of `v` in `R`.  The lemmas extend a good colouring to one more vertex, to a set
coloured greedily, and to a clique by Hall's theorem.  `two_cliques` is the counting step of
Cranston–Rabern, Lemmas 3.6, 3.7 and 3.10: if nonadjacent vertices of `D` have disjoint lists, the
lists are larger than the degrees in `D` by at least two and all lie in a set of `|D| + 2` colours,
then `G[D]` is a disjoint union of two cliques.
-/

open Finset

namespace BK9

namespace MuleLists

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- `c` is a proper colouring of `G[R]` with the colours `0, …, 7`. -/
def Good (G : SimpleGraph V) (c : V → ℕ) (R : Finset V) : Prop :=
  (∀ v ∈ R, c v < 8) ∧ ∀ u ∈ R, ∀ v ∈ R, G.Adj u v → c u ≠ c v

/-- The colours on the neighbours of `v` in `R`. -/
def seen (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → ℕ) (R : Finset V) (v : V) : Finset ℕ :=
  (anchors G R v).image c

omit [DecidableEq V] in
theorem mem_seen {c : V → ℕ} {R : Finset V} {v : V} {a : ℕ} :
    a ∈ seen G c R v ↔ ∃ u ∈ R, G.Adj v u ∧ c u = a := by
  simp [seen, and_assoc]

omit [DecidableEq V] in
theorem card_seen_le (c : V → ℕ) (R : Finset V) (v : V) : (seen G c R v).card ≤ degIn G R v :=
  card_image_le

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem Good.mono {c : V → ℕ} {R R' : Finset V} (h : Good G c R) (hs : R' ⊆ R) : Good G c R' :=
  ⟨fun v hv => h.1 v (hs hv), fun u hu v hv => h.2 u (hs hu) v (hs hv)⟩

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem Good.congr {c c' : V → ℕ} {R : Finset V} (h : Good G c R) (he : ∀ v ∈ R, c' v = c v) :
    Good G c' R :=
  ⟨fun v hv => by rw [he v hv]; exact h.1 v hv,
    fun u hu v hv => by rw [he u hu, he v hv]; exact h.2 u hu v hv⟩

/-- Give the new vertex `v` a colour it does not see. -/
theorem extend_one {c : V → ℕ} {R : Finset V} (hc : Good G c R) {v : V} (hv : v ∉ R) {a : ℕ}
    (ha : a < 8) (hs : a ∉ seen G c R v) : Good G (Function.update c v a) (insert v R) := by
  have hne : ∀ u ∈ R, u ≠ v := fun u hu h => hv (h ▸ hu)
  have key : ∀ u ∈ R, G.Adj v u → c u ≠ a := fun u hu h he => hs (mem_seen.mpr ⟨u, hu, h, he⟩)
  refine ⟨?_, ?_⟩
  · intro u hu
    rcases mem_insert.mp hu with rfl | hu
    · simpa using ha
    · rw [Function.update_of_ne (hne u hu)]; exact hc.1 u hu
  · intro u hu w hw huw
    rcases mem_insert.mp hu with h1 | hu' <;> rcases mem_insert.mp hw with h2 | hw'
    · exact absurd (h1.trans h2.symm) huw.ne
    · subst h1
      rw [Function.update_self, Function.update_of_ne (hne w hw')]
      exact (key w hw' huw).symm
    · subst h2
      rw [Function.update_self, Function.update_of_ne (hne u hu')]
      exact key u hu' huw.symm
    · rw [Function.update_of_ne (hne u hu'), Function.update_of_ne (hne w hw')]
      exact hc.2 u hu' w hw' huw

/-- Colour the vertices of `D` one after another: possible if each has at most seven neighbours
in `R ∪ D`. -/
theorem extend_greedy {c : V → ℕ} {R D : Finset V} (hc : Good G c R) (hd : Disjoint D R)
    (h : ∀ v ∈ D, degIn G (R ∪ D) v ≤ 7) :
    ∃ c', (∀ v ∈ R, c' v = c v) ∧ Good G c' (R ∪ D) := by
  induction D using Finset.induction_on with
  | empty => exact ⟨c, fun _ _ => rfl, by simpa using hc⟩
  | insert v D hvD ih =>
    have hsub : R ∪ D ⊆ R ∪ insert v D := union_subset_union_right (subset_insert v D)
    obtain ⟨c', he, hc'⟩ := ih (hd.mono_left (subset_insert v D)) fun u hu =>
      (degIn_mono hsub u).trans (h u (mem_insert_of_mem hu))
    have hvR : v ∉ R := Finset.disjoint_left.mp hd (mem_insert_self v D)
    have hv : v ∉ R ∪ D := fun hm => (mem_union.mp hm).elim hvR hvD
    have h1 := (card_seen_le (G := G) c' (R ∪ D) v).trans
      ((degIn_mono hsub v).trans (h v (mem_insert_self v D)))
    obtain ⟨a, ha, has⟩ := exists_notMem_of_card (L := range 8) (F := seen G c' (R ∪ D) v)
      (by rw [card_range]; omega)
    refine ⟨Function.update c' v a, ?_, ?_⟩
    · intro u hu
      rw [Function.update_of_ne (fun e : u = v => hvR (e ▸ hu))]; exact he u hu
    · rw [union_insert]
      exact extend_one hc' hv (mem_range.mp ha) has

/-- Colour the set `C` with distinct colours, by Hall's theorem. `P` collects colours that are
given up; every vertex of `C` sees at most one colour outside `P`.  The only obstruction is a
colour outside `P` seen by all of `C`. -/
theorem extend_clique {c : V → ℕ} {R C : Finset V} (hc : Good G c R) (hd : Disjoint C R)
    (P : Finset ℕ) (hP : P.card + C.card ≤ 8) (h1 : ∀ v ∈ C, (seen G c R v \ P).card ≤ 1) :
    (∃ c', (∀ v ∈ R, c' v = c v) ∧ Good G c' (R ∪ C)) ∨
      ∃ d, d ∉ P ∧ ∀ v ∈ C, d ∈ seen G c R v := by
  by_cases hno : ∃ d, d ∉ P ∧ ∀ v ∈ C, d ∈ seen G c R v
  · exact Or.inr hno
  left
  push Not at hno
  have hT : C.card ≤ (range 8 \ P).card := by
    have := le_card_sdiff P (range 8)
    rw [card_range] at this
    omega
  have hall : ∀ s : Finset C, s.card ≤ (s.biUnion fun v => range 8 \ seen G c R v.1).card := by
    intro s
    by_cases hs : s.card = C.card
    · have hall : ∀ v ∈ C, ∀ hv : v ∈ C, (⟨v, hv⟩ : C) ∈ s := by
        intro v _ hv
        have : s = univ := by
          rw [← card_eq_iff_eq_univ, hs, Fintype.card_coe]
        rw [this]; exact mem_univ _
      rw [hs]
      refine hT.trans (card_le_card ?_)
      intro d hd
      obtain ⟨v, hv, hvd⟩ := hno d (mem_sdiff.mp hd).2
      exact mem_biUnion.mpr ⟨⟨v, hv⟩, hall v hv hv, mem_sdiff.mpr ⟨(mem_sdiff.mp hd).1, hvd⟩⟩
    · rcases s.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
      · simp
      · have hlt : s.card < C.card := by
          refine lt_of_le_of_ne ?_ hs
          have := card_le_univ s
          rwa [Fintype.card_coe] at this
        have h2 : (range 8 \ P) \ (seen G c R v.1 \ P) ⊆ range 8 \ seen G c R v.1 := by
          intro d hd
          simp only [mem_sdiff, not_and, not_not] at hd ⊢
          exact ⟨hd.1.1, fun h => hd.1.2 (hd.2 h)⟩
        have h3 := le_card_sdiff (seen G c R v.1 \ P) (range 8 \ P)
        have h4 := h1 v.1 v.2
        have h5 := card_le_card h2
        have h6 : (range 8 \ seen G c R v.1).card ≤
            (s.biUnion fun v => range 8 \ seen G c R v.1).card :=
          card_le_card (subset_biUnion_of_mem (fun v : C => range 8 \ seen G c R v.1) hv)
        omega
  obtain ⟨f, hinj, hf⟩ := (all_card_le_biUnion_card_iff_exists_injective _).mp hall
  have hR : ∀ v ∈ R, v ∉ C := fun v hv h => Finset.disjoint_left.mp hd h hv
  have cross : ∀ u (hu : u ∈ C), ∀ v ∈ R, G.Adj u v → f ⟨u, hu⟩ ≠ c v := by
    intro u hu v hv huv he
    exact (mem_sdiff.mp (hf ⟨u, hu⟩)).2 (mem_seen.mpr ⟨v, hv, huv, he.symm⟩)
  refine ⟨fun v => if h : v ∈ C then f ⟨v, h⟩ else c v, ?_, ?_, ?_⟩
  · intro v hv; simp [hR v hv]
  · intro v hv
    by_cases h : v ∈ C
    · simp only [h, dite_true]
      exact mem_range.mp (mem_sdiff.mp (hf ⟨v, h⟩)).1
    · simp only [h, dite_false]
      exact hc.1 v ((mem_union.mp hv).resolve_right h)
  · intro u hu v hv huv
    by_cases h : u ∈ C <;> by_cases h' : v ∈ C <;> simp only [h, h', dite_true, dite_false]
    · exact fun he => huv.ne (congrArg Subtype.val (hinj he))
    · exact cross u h v ((mem_union.mp hv).resolve_right h') huv
    · exact (cross v h' u ((mem_union.mp hu).resolve_right h) huv.symm).symm
    · exact hc.2 u ((mem_union.mp hu).resolve_right h) v ((mem_union.mp hv).resolve_right h') huv

/-- The counting step behind Cranston–Rabern 3.6, 3.7 and 3.10. -/
theorem two_cliques {D : Finset V} {L : V → Finset ℕ} {P : Finset ℕ} (hP : P.card ≤ D.card + 2)
    (hL : ∀ v ∈ D, L v ⊆ P) (hcard : ∀ v ∈ D, degIn G D v + 2 ≤ (L v).card)
    (hdis : ∀ u ∈ D, ∀ v ∈ D, u ≠ v → ¬ G.Adj u v → Disjoint (L u) (L v))
    {u v : V} (hu : u ∈ D) (hv : v ∈ D) (huv : u ≠ v) (hn : ¬ G.Adj u v) :
    degIn G D u + degIn G D v + 2 = D.card ∧ (L u).card + (L v).card ≤ P.card ∧
      ∀ w ∈ D, w ≠ u → w ≠ v → (G.Adj w u ↔ ¬ G.Adj w v) := by
  classical
  have hpair : Indep G {u, v} := by
    intro a ha b hb hab
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact G.loopless.irrefl _ hab
    · exact hn hab
    · exact hn hab.symm
    · exact G.loopless.irrefl _ hab
  obtain ⟨J, hJ, hmax⟩ := (D.powerset.filter fun J => Indep G J ∧ {u, v} ⊆ J).exists_max_image card
    ⟨{u, v}, by
      simp only [mem_filter, mem_powerset]
      exact ⟨insert_subset hu (singleton_subset_iff.mpr hv), hpair, Subset.rfl⟩⟩
  simp only [mem_filter, mem_powerset] at hJ hmax
  obtain ⟨hJD, hJi, hJuv⟩ := hJ
  have hdom : D \ J ⊆ J.biUnion (anchors G D) := by
    intro w hw
    obtain ⟨hwD, hwJ⟩ := mem_sdiff.mp hw
    by_contra hno
    have h1 : ∀ j ∈ J, ¬ G.Adj w j := fun j hj h =>
      hno (mem_biUnion.mpr ⟨j, hj, mem_anchors.mpr ⟨hwD, h.symm⟩⟩)
    have := hmax (insert w J) ⟨insert_subset hwD hJD, hJi.insert_of h1,
      hJuv.trans (subset_insert _ _)⟩
    rw [card_insert_of_notMem hwJ] at this
    omega
  have h1 : D.card - J.card ≤ ∑ j ∈ J, degIn G D j := by
    rw [← card_sdiff_of_subset hJD]
    exact (card_le_card hdom).trans card_biUnion_le
  have h2 : ∑ j ∈ J, (L j).card ≤ P.card := by
    rw [← card_biUnion fun a ha b hb hab => hdis a (hJD ha) b (hJD hb) hab (hJi a ha b hb)]
    exact card_le_card (biUnion_subset.mpr fun j hj => hL j (hJD hj))
  have h3 : ∑ j ∈ J, (degIn G D j + 2) ≤ ∑ j ∈ J, (L j).card :=
    sum_le_sum fun j hj => hcard j (hJD hj)
  rw [sum_add_distrib, sum_const, smul_eq_mul] at h3
  have h4 := card_le_card hJD
  have h5 : ({u, v} : Finset V).card = 2 := card_pair huv
  have hJe : J = {u, v} := (eq_of_subset_of_card_le hJuv (by omega)).symm
  subst hJe
  simp only [sum_pair huv] at h1 h2 h3
  have h6 : D \ {u, v} ⊆ anchors G D u ∪ anchors G D v := by
    intro w hw
    obtain ⟨j, hj, hwj⟩ := mem_biUnion.mp (hdom hw)
    rcases mem_insert.mp hj with e | e
    · rw [e] at hwj; exact mem_union_left _ hwj
    · rw [mem_singleton.mp e] at hwj; exact mem_union_right _ hwj
  have h7 := card_le_card h6
  rw [card_sdiff_of_subset hJD, h5] at h7
  have h8 := card_union_add_card_inter (anchors G D u) (anchors G D v)
  have h9 : (anchors G D u).card = degIn G D u := rfl
  have h10 : (anchors G D v).card = degIn G D v := rfl
  refine ⟨by omega, h2, ?_⟩
  intro w hw hwu hwv
  have h11 : w ∉ anchors G D u ∩ anchors G D v := by
    rw [card_eq_zero.mp (show (anchors G D u ∩ anchors G D v).card = 0 by omega)]
    exact notMem_empty w
  have h12 := h6 (mem_sdiff.mpr ⟨hw, by simp [hwu, hwv]⟩)
  simp only [mem_inter, mem_union, mem_anchors, hw, true_and, G.adj_comm u w, G.adj_comm v w]
    at h11 h12
  tauto

end MuleLists

end BK9

end

/-! ## BK9.MuleLemmas -/

section
/-!
# Cranston–Rabern's lemmas on mules, at `Δ = 9`

Source for the statements: arXiv 1203.5380, Section 2.  Everything is proved here from the
definition of `Mule`; nothing is quoted.  The proofs are specialised to `Δ = 9` and differ from the
paper in places: the main tool is `MuleLemmas.merge` (minimality after adding edges and merging at
most two independent sets), and the list-colouring lemmas of the paper's Section 3 are not used.

Main results: `Mule.noSix` (CR 2.16), `Mule.degIn_eight_le_one` (2.11), `Mule.eight_disjoint`,
`Mule.exists_ne` (2.6), `Mule.exists_eq` (2.14), `Mule.low_adj` (degree-8 vertices form a clique),
and in `ChildMinimal`: `no_K9_minus_edge` (2.5), `different_lists` (2.7), `no_K6_join_three`
(2.8, 2.9), `no_join_point_add_clique` (2.10), `card_le_four` (2.12), `exists_ne_eq` (2.15).

All but `low_adj` hold for `ChildMinimal` graphs, which use only that `G` has fewest vertices, not
that it has most edges.  A counterexample with fewest vertices among those with bounded
independence number is also `ChildMinimal` (`childMinimal_of_alpha`).
-/

open Finset

namespace BK9

/-- `G` refutes the statement, and no smaller *child* of `G` does.  A child (Cranston–Rabern,
Definition 3) is the image of an induced subgraph `G[R]` under a map `f` that keeps edges; `G'` may
have further edges.  Only children with fewer vertices than `G` are considered here, so this is
weaker than being a mule (`Mule.childMinimal`), and it also holds for a counterexample of fewest
vertices among those with independence number at most `m` (`childMinimal_of_alpha`). -/
structure ChildMinimal {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop extends Counterexample G where
  child : ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj] (f : V → V) (R : Finset V),
    R.image f ≠ univ → (∀ u ∈ R, ∀ v ∈ R, G.Adj u v → G'.Adj (f u) (f v)) →
    (∀ v ∈ R.image f, degIn G' (R.image f) v ≤ 9) →
    (∀ K ⊆ R.image f, ¬ G'.IsNClique 9 K) → ColOn G' (R.image f) 8

section Sources

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem Mule.childMinimal (hG : Mule G) : ChildMinimal G :=
  ⟨hG.toCounterexample, fun G' _ _ _ hR _ hdeg hK => hG.colOn_of_lt G' hR hdeg hK⟩

/-- A counterexample with fewest vertices among those with no `m + 1` independent vertices is
child-minimal: an independent set of a child lifts to one of `G`. -/
theorem childMinimal_of_alpha {m : ℕ} (hG : Counterexample G)
    (hα : ∀ T, Indep G T → T.card ≤ m)
    (hmin : ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Counterexample H → (∀ T, Indep H T → T.card ≤ m) → Fintype.card V ≤ Fintype.card W) :
    ChildMinimal G := by
  classical
  refine ⟨hG, fun G' _ f R hR hf hdeg hK => ?_⟩
  obtain ⟨A, hA⟩ : ∃ A, A = R.image f := ⟨_, rfl⟩
  rw [← hA] at hR hdeg hK ⊢
  rw [colOn_iff]
  by_contra hno
  have hC : Counterexample (G'.induce (↑A : Set V)) := by
    refine ⟨fun v => ?_, ?_, hno⟩
    · rw [degree_induce_eq_degIn]; exact hdeg v.1 v.2
    · intro K hcl
      refine hK (K.map (Function.Embedding.subtype _)) ?_ ?_
      · intro x hx
        obtain ⟨y, -, rfl⟩ := mem_map.mp hx
        exact y.2
      · refine ⟨?_, by rw [card_map]; exact hcl.card_eq⟩
        intro a ha b hb hab
        obtain ⟨a', ha', rfl⟩ := mem_map.mp (mem_coe.mp ha)
        obtain ⟨b', hb', rfl⟩ := mem_map.mp (mem_coe.mp hb)
        exact hcl.isClique ha' hb' (fun h => hab (congrArg _ h))
  have lift : ∀ a : (↑A : Set V), ∃ r ∈ R, f r = a.1 := fun a =>
    mem_image.mp (by rw [← hA]; exact a.2)
  choose s hsR hsf using lift
  have hinj : Function.Injective s := fun a b h => Subtype.ext (by rw [← hsf a, ← hsf b, h])
  have h1 := hmin _ (G'.induce (↑A : Set V)) hC (by
    intro T hT
    rw [← card_image_of_injective T hinj]
    refine hα _ fun a ha b hb hab => ?_
    obtain ⟨a', ha', rfl⟩ := mem_image.mp ha
    obtain ⟨b', hb', rfl⟩ := mem_image.mp hb
    have h := hf _ (hsR a') _ (hsR b') hab
    rw [hsf, hsf] at h
    exact hT a' ha' b' hb' h)
  have h2 : Fintype.card (↑A : Set V) = A.card := by simp
  have h3 : A.card < Fintype.card V := by
    rw [← card_univ]; exact card_lt_card (Finset.ssubset_univ_iff.mpr hR)
  omega

/-- Adding edges to a proper induced subgraph. -/
theorem ChildMinimal.colOn_of_le (hG : ChildMinimal G) (G' : SimpleGraph V) [DecidableRel G'.Adj]
    (hle : ∀ u v, G.Adj u v → G'.Adj u v) {R : Finset V} (hR : R ≠ univ)
    (hdeg : ∀ v ∈ R, degIn G' R v ≤ 9) (hK : ∀ K ⊆ R, ¬ G'.IsNClique 9 K) : ColOn G' R 8 := by
  have h := hG.child G' id R
  rw [image_id] at h
  exact h hR (fun u _ v _ huv => hle u v huv) hdeg hK

theorem ChildMinimal.colOn (hG : ChildMinimal G) {R : Finset V} (hR : R ≠ univ) : ColOn G R 8 :=
  hG.colOn_of_le G (fun _ _ h => h) hR (fun v _ => (degIn_le_degree R v).trans (hG.degree_le v))
    (fun K _ => hG.cliqueFree K)

end Sources

namespace MuleLemmas

open MuleLists

section Basics

variable {V : Type*} [DecidableEq V]

/-- The vertices of `X` with a neighbour in `S`. -/
def nb (G : SimpleGraph V) [DecidableRel G.Adj] (X S : Finset V) : Finset V :=
  S.biUnion (anchors G X)

theorem mem_nb {G : SimpleGraph V} [DecidableRel G.Adj] {X S : Finset V} {v : V} :
    v ∈ nb G X S ↔ v ∈ X ∧ ∃ s ∈ S, G.Adj s v := by
  simp only [nb, mem_biUnion, mem_anchors]
  tauto

theorem nb_subset {G : SimpleGraph V} [DecidableRel G.Adj] {X S : Finset V} : nb G X S ⊆ X :=
  fun _ h => (mem_nb.mp h).1

end Basics

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem no_good (hG : ChildMinimal G) {c : V → ℕ} (h : Good G c univ) : False :=
  hG.not_colorable ((colOn_univ_iff G 8).mp ⟨c, h.1, h.2⟩)

theorem no_K9 (hG : ChildMinimal G) {K : Finset V} (h : K.card = 9) (hK : CliqueOn G K) : False :=
  hG.cliqueFree K ⟨fun _ ha _ hb hab => hK _ ha _ hb hab, h⟩

/-- **Minimality after merging** (Cranston–Rabern, Lemma 2.2).  `G₁` is any graph on the vertices
of `G` containing `G`, and `S`, `T` are disjoint independent sets of `G₁[R]`.  Merge `S` to one vertex and `T` to
one vertex.  If the result is smaller than `G`, has maximum degree at most 9 and no 9-clique, then
`G₁[R]` has a proper 8-colouring that is constant on `S` and constant on `T`.  Either set may be
empty. -/
theorem merge (hG : ChildMinimal G) (G₁ : SimpleGraph V) [DecidableRel G₁.Adj]
    (hle : ∀ u v, G.Adj u v → G₁.Adj u v) {R S T : Finset V}
    (hS : S ⊆ R) (hT : T ⊆ R) (hST : Disjoint S T) (iS : Indep G₁ S) (iT : Indep G₁ T)
    (hsmall : R ≠ univ ∨ 2 ≤ S.card)
    (hdeg : ∀ v ∈ R, v ∉ S → v ∉ T → degIn G₁ R v ≤ 9)
    (nS : (nb G₁ (R \ (S ∪ T)) S).card + T.card ≤ 9)
    (nT : (nb G₁ (R \ (S ∪ T)) T).card + S.card ≤ 9)
    (k0 : ∀ K ⊆ R \ (S ∪ T), K.card = 9 → CliqueOn G₁ K → False)
    (kS : ∀ K ⊆ nb G₁ (R \ (S ∪ T)) S, K.card = 8 → CliqueOn G₁ K → False)
    (kT : ∀ K ⊆ nb G₁ (R \ (S ∪ T)) T, K.card = 8 → CliqueOn G₁ K → False)
    (kST : ∀ K, K ⊆ nb G₁ (R \ (S ∪ T)) S → K ⊆ nb G₁ (R \ (S ∪ T)) T → K.card = 7 →
      CliqueOn G₁ K → False) :
    ∃ c, Good G₁ c R ∧ (∀ u ∈ S, ∀ v ∈ S, c u = c v) ∧ ∀ u ∈ T, ∀ v ∈ T, c u = c v := by
  classical
  rcases R.eq_empty_or_nonempty with rfl | ⟨r₀, -⟩
  · refine ⟨fun _ => 0, ⟨fun v hv => absurd hv (notMem_empty v), fun v hv =>
      absurd hv (notMem_empty v)⟩, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, S.Nonempty → s ∈ S := by
    by_cases h : S.Nonempty
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨r₀, fun h' => absurd h' h⟩
  obtain ⟨t, ht⟩ : ∃ t, T.Nonempty → t ∈ T := by
    by_cases h : T.Nonempty
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨r₀, fun h' => absurd h' h⟩
  have dST : ∀ v, v ∈ S → v ∈ T → False := fun v h h' => Finset.disjoint_left.mp hST h h'
  obtain ⟨f, fS, fT, f0⟩ : ∃ f : V → V, (∀ v ∈ S, f v = s) ∧ (∀ v ∈ T, f v = t) ∧
      ∀ v, v ∉ S → v ∉ T → f v = v := by
    refine ⟨fun v => if v ∈ S then s else if v ∈ T then t else v, ?_, ?_, ?_⟩
    · intro v hv; simp [hv]
    · intro v hv
      have h : v ∉ S := fun h => dST v h hv
      simp [hv, h]
    · intro v h1 h2; simp [h1, h2]
  -- membership of `f v` tells where `v` lies
  have gS : ∀ v, f v ∈ S → v ∈ S := by
    intro v hv
    by_contra h
    by_cases h' : v ∈ T
    · rw [fT v h'] at hv; exact dST t hv (ht ⟨v, h'⟩)
    · rw [f0 v h h'] at hv; exact h hv
  have gT : ∀ v, f v ∈ T → v ∈ T := by
    intro v hv
    by_contra h
    by_cases h' : v ∈ S
    · rw [fS v h'] at hv; exact dST s (hs ⟨v, h'⟩) hv
    · rw [f0 v h' h] at hv; exact h hv
  have mS : ∀ v ∈ S, f v ∈ S := fun v hv => by rw [fS v hv]; exact hs ⟨v, hv⟩
  have mT : ∀ v ∈ T, f v ∈ T := fun v hv => by rw [fT v hv]; exact ht ⟨v, hv⟩
  have g0 : ∀ v, f v ∉ S → f v ∉ T → f v = v :=
    fun v h1 h2 => f0 v (fun h => h1 (mS v h)) (fun h => h2 (mT v h))
  have fR : ∀ v ∈ R, f v ∈ R := by
    intro v hv
    by_cases h1 : v ∈ S
    · exact hS (mS v h1)
    · by_cases h2 : v ∈ T
      · exact hT (mT v h2)
      · rw [f0 v h1 h2]; exact hv
  let G' : SimpleGraph V :=
    { Adj := fun a b => a ≠ b ∧ ∃ u ∈ R, ∃ v ∈ R, f u = a ∧ f v = b ∧ G₁.Adj u v
      symm := ⟨by
        rintro a b ⟨hab, u, hu, v, hv, h1, h2, h3⟩
        exact ⟨hab.symm, v, hv, u, hu, h2, h1, h3.symm⟩⟩
      loopless := ⟨fun a h => h.1 rfl⟩ }
  have hA : R.image f ≠ univ := by
    intro h
    rcases hsmall with h1 | h1
    · refine h1 (univ_subset_iff.mp ?_)
      rw [← h]
      exact image_subset_iff.mpr fR
    · obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (show 1 < S.card by omega)
      have key : ∀ a ∈ S, a = s := by
        intro a ha
        obtain ⟨v, -, hv⟩ := mem_image.mp (by rw [h]; exact mem_univ a : a ∈ R.image f)
        rw [← hv]
        exact fS v (gS v (by rw [hv]; exact ha))
      exact hab ((key a ha).trans (key b hb).symm)
  have X0 : ∀ v ∈ R, v ∉ S → v ∉ T → v ∈ R \ (S ∪ T) := by
    intro v h1 h2 h3
    exact mem_sdiff.mpr ⟨h1, fun h => (mem_union.mp h).elim h2 h3⟩
  -- neighbours of the merged vertices
  have nbS : ∀ a b, a ∈ S → G'.Adj a b → b ∈ nb G₁ (R \ (S ∪ T)) S ∨ b ∈ T := by
    rintro a b ha ⟨-, u, hu, v, hv, h1, h2, h3⟩
    have huS : u ∈ S := gS u (by rw [h1]; exact ha)
    by_cases hvT : v ∈ T
    · right; rw [← h2]; exact mT v hvT
    · have hvS : v ∉ S := fun h => iS u huS v h h3
      left
      rw [← h2, f0 v hvS hvT]
      exact mem_nb.mpr ⟨X0 v hv hvS hvT, u, huS, h3⟩
  have nbT : ∀ a b, a ∈ T → G'.Adj a b → b ∈ nb G₁ (R \ (S ∪ T)) T ∨ b ∈ S := by
    rintro a b ha ⟨-, u, hu, v, hv, h1, h2, h3⟩
    have huT : u ∈ T := gT u (by rw [h1]; exact ha)
    by_cases hvS : v ∈ S
    · right; rw [← h2]; exact mS v hvS
    · have hvT : v ∉ T := fun h => iT u huT v h h3
      left
      rw [← h2, f0 v hvS hvT]
      exact mem_nb.mpr ⟨X0 v hv hvS hvT, u, huT, h3⟩
  have edge : ∀ u ∈ R, ∀ v ∈ R, G₁.Adj u v → G'.Adj (f u) (f v) := by
    intro u hu v hv huv
    refine ⟨?_, u, hu, v, hv, rfl, rfl, huv⟩
    intro he
    by_cases h1 : u ∈ S
    · exact iS u h1 v (gS v (he ▸ mS u h1)) huv
    · by_cases h2 : u ∈ T
      · exact iT u h2 v (gT v (he ▸ mT u h2)) huv
      · have h3 : v ∉ S := fun h => h1 (gS u (he ▸ mS v h))
        have h4 : v ∉ T := fun h => h2 (gT u (he ▸ mT v h))
        rw [f0 u h1 h2, f0 v h3 h4] at he
        exact huv.ne he
  have hcol : ColOn G' (R.image f) 8 := by
    refine hG.child G' f R hA ?_ ?_ ?_
    · intro u hu v hv huv
      exact edge u hu v hv (hle u v huv)
    · intro a ha
      by_cases h1 : a ∈ S
      · refine (card_le_card (t := nb G₁ (R \ (S ∪ T)) S ∪ T) ?_).trans
          ((card_union_le _ _).trans nS)
        intro b hb
        exact mem_union.mpr (nbS a b h1 (mem_anchors.mp hb).2)
      · by_cases h2 : a ∈ T
        · refine (card_le_card (t := nb G₁ (R \ (S ∪ T)) T ∪ S) ?_).trans
            ((card_union_le _ _).trans nT)
          intro b hb
          exact mem_union.mpr (nbT a b h2 (mem_anchors.mp hb).2)
        · obtain ⟨v, hv, rfl⟩ := mem_image.mp ha
          have h3 := g0 v h1 h2
          rw [h3] at h1 h2 ⊢
          refine (card_le_card (t := (anchors G₁ R v).image f) ?_).trans
            (card_image_le.trans (hdeg v hv h1 h2))
          intro b hb
          obtain ⟨-, u, hu, w, hw, e1, e2, e3⟩ := (mem_anchors.mp hb).2
          have : u = v := by
            rw [← g0 u (by rw [e1]; exact h1) (by rw [e1]; exact h2), e1]
          subst this
          exact mem_image.mpr ⟨w, mem_anchors.mpr ⟨hw, e3⟩, e2⟩
    · intro K hK hcl
      have hKadj : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → G'.Adj a b := fun a ha b hb hab =>
        hcl.isClique ha hb hab
      have hKc := hcl.card_eq
      have hKS : (K ∩ S).card ≤ 1 := by
        refine card_le_one.mpr ?_
        have : ∀ a ∈ K ∩ S, a = s := by
          intro a ha
          obtain ⟨v, -, rfl⟩ := mem_image.mp (hK (mem_inter.mp ha).1)
          exact fS v (gS v (mem_inter.mp ha).2)
        intro a ha b hb
        rw [this a ha, this b hb]
      have hKT : (K ∩ T).card ≤ 1 := by
        refine card_le_one.mpr ?_
        have : ∀ a ∈ K ∩ T, a = t := by
          intro a ha
          obtain ⟨v, -, rfl⟩ := mem_image.mp (hK (mem_inter.mp ha).1)
          exact fT v (gT v (mem_inter.mp ha).2)
        intro a ha b hb
        rw [this a ha, this b hb]
      let K0 := K \ (S ∪ T)
      have hK0 : K0 ⊆ R \ (S ∪ T) := by
        intro a ha
        obtain ⟨haK, haST⟩ := mem_sdiff.mp ha
        obtain ⟨v, hv, rfl⟩ := mem_image.mp (hK haK)
        exact mem_sdiff.mpr ⟨fR v hv, haST⟩
      have hcard : K0.card + (K ∩ S).card + (K ∩ T).card = 9 := by
        have h1 := card_sdiff_add_card_inter K (S ∪ T)
        rw [inter_union_distrib_left, card_union_of_disjoint
          (hST.mono inter_subset_right inter_subset_right)] at h1
        have : K0.card = (K \ (S ∪ T)).card := rfl
        omega
      have h0 : ∀ u, f u ∈ K0 → f u = u := fun u hu => by
        have := (mem_sdiff.mp hu).2
        exact g0 u (fun h => this (mem_union_left _ h)) (fun h => this (mem_union_right _ h))
      have hKcl : CliqueOn G₁ K0 := by
        intro a ha b hb hab
        obtain ⟨-, u, hu, v, hv, e1, e2, e3⟩ :=
          hKadj a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1 hab
        rw [← e1] at ha
        rw [← e2] at hb
        rw [← e1, ← e2, h0 u ha, h0 v hb]
        exact e3
      have inS : (K ∩ S).Nonempty → K0 ⊆ nb G₁ (R \ (S ∪ T)) S := by
        rintro ⟨a, ha⟩ b hb
        obtain ⟨haK, haS⟩ := mem_inter.mp ha
        obtain ⟨hbK, hbS⟩ := mem_sdiff.mp hb
        have hab : a ≠ b := fun h => hbS (mem_union_left _ (h ▸ haS))
        exact (nbS a b haS (hKadj a haK b hbK hab)).resolve_right
          fun h => hbS (mem_union_right _ h)
      have inT : (K ∩ T).Nonempty → K0 ⊆ nb G₁ (R \ (S ∪ T)) T := by
        rintro ⟨a, ha⟩ b hb
        obtain ⟨haK, haS⟩ := mem_inter.mp ha
        obtain ⟨hbK, hbS⟩ := mem_sdiff.mp hb
        have hab : a ≠ b := fun h => hbS (mem_union_right _ (h ▸ haS))
        exact (nbT a b haS (hKadj a haK b hbK hab)).resolve_right
          fun h => hbS (mem_union_left _ h)
      rcases (K ∩ S).eq_empty_or_nonempty with e1 | e1 <;>
        rcases (K ∩ T).eq_empty_or_nonempty with e2 | e2
      · rw [e1, e2, card_empty] at hcard
        exact k0 K0 hK0 (by omega) hKcl
      · have := card_pos.mpr e2
        rw [e1, card_empty] at hcard
        exact kT K0 (inT e2) (by omega) hKcl
      · have := card_pos.mpr e1
        rw [e2, card_empty] at hcard
        exact kS K0 (inS e1) (by omega) hKcl
      · have := card_pos.mpr e1
        have := card_pos.mpr e2
        exact kST K0 (inS e1) (inT e2) (by omega) hKcl
  obtain ⟨d, hd1, hd2⟩ := hcol
  refine ⟨fun v => d (f v), ⟨fun v hv => hd1 _ (mem_image_of_mem f hv), ?_⟩, ?_, ?_⟩
  · intro u hu v hv huv
    exact hd2 _ (mem_image_of_mem f hu) _ (mem_image_of_mem f hv) (edge u hu v hv huv)
  · intro u hu v hv; simp only [fS u hu, fS v hv]
  · intro u hu v hv; simp only [fT u hu, fT v hv]

/-! ### Small facts about degrees and cliques -/

theorem deg_compl (hG : ChildMinimal G) (C : Finset V) (v : V) :
    degIn G (univ \ C) v + degIn G C v ≤ 9 := by
  have h := degIn_union (G := G) (sdiff_disjoint (s := C) (t := univ)) v
  rw [sdiff_union_of_subset (subset_univ C), degIn_univ] at h
  have := hG.degree_le v
  omega

omit [Fintype V] in
theorem clique_degIn {C : Finset V} (hC : CliqueOn G C) {c : V} (hc : c ∈ C) :
    C.card ≤ degIn G C c + 1 := by
  have := le_degIn_of_subset (G := G) (erase_subset c C)
    fun t ht => hC c hc t (mem_erase.mp ht).2 (mem_erase.mp ht).1.symm
  rw [card_erase_of_mem hc] at this
  omega

omit [Fintype V] [DecidableRel G.Adj] in
theorem clique_insert {C : Finset V} (hC : CliqueOn G C) {x : V} (hx : ∀ c ∈ C, G.Adj c x) :
    CliqueOn G (insert x C) := by
  intro a ha b hb hab
  rcases mem_insert.mp ha with e1 | h1 <;> rcases mem_insert.mp hb with e2 | h2
  · exact absurd (e1.trans e2.symm) hab
  · rw [e1]; exact (hx b h2).symm
  · rw [e2]; exact hx a h1
  · exact hC a h1 b h2 hab

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem clique_mono {C D : Finset V} (hC : CliqueOn G C) (h : D ⊆ C) : CliqueOn G D :=
  fun a ha b hb => hC a (h ha) b (h hb)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem notMem_of_adj {C : Finset V} {x : V} (hx : ∀ c ∈ C, G.Adj c x) : x ∉ C :=
  fun h => G.loopless.irrefl x (hx x h)

omit [Fintype V] in
theorem nb_pair_le {X : Finset V} {x y : V} :
    (nb G X {x, y}).card ≤ degIn G X x + degIn G X y := by
  have : nb G X {x, y} = anchors G X x ∪ anchors G X y := by
    ext v; simp [mem_nb, mem_anchors, and_or_left]
  rw [this]; exact card_union_le _ _

omit [Fintype V] in
theorem nb_mono {X Y S : Finset V} (h : X ⊆ Y) : nb G X S ⊆ nb G Y S :=
  fun _ hv => mem_nb.mpr ⟨h (mem_nb.mp hv).1, (mem_nb.mp hv).2⟩

omit [Fintype V] [DecidableRel G.Adj] in
theorem indep_pair {x y : V} (h : ¬ G.Adj x y) : Indep G {x, y} := by
  intro a ha b hb hab
  simp only [mem_insert, mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact G.loopless.irrefl _ hab
  · exact h hab
  · exact h hab.symm
  · exact G.loopless.irrefl _ hab

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem indep_empty : Indep G ∅ := fun a ha => absurd ha (notMem_empty a)

omit [Fintype V] in
theorem nb_empty {X : Finset V} : nb G X ∅ = ∅ := rfl

/-- Merging two small independent sets with few neighbours is always possible. -/
theorem merge_small (hG : ChildMinimal G) {R S T : Finset V} (hS : S ⊆ R) (hT : T ⊆ R)
    (hST : Disjoint S T) (iS : Indep G S) (iT : Indep G T) (h2 : 2 ≤ S.card) (h3 : S.card ≤ 3)
    (h4 : T.card ≤ 3) (nS : (nb G R S).card ≤ 6) (nT : (nb G R T).card ≤ 6) :
    ∃ c, Good G c R ∧ (∀ u ∈ S, ∀ v ∈ S, c u = c v) ∧ ∀ u ∈ T, ∀ v ∈ T, c u = c v := by
  have nS' := (card_le_card (nb_mono (G := G) (S := S) (sdiff_subset (s := R) (t := S ∪ T)))).trans nS
  have nT' := (card_le_card (nb_mono (G := G) (S := T) (sdiff_subset (s := R) (t := S ∪ T)))).trans nT
  refine merge hG G (fun _ _ h => h) hS hT hST iS iT (Or.inr h2)
    (fun v _ _ _ => (degIn_le_degree R v).trans (hG.degree_le v)) (by omega) (by omega)
    (fun K _ h h' => no_K9 hG h h') ?_ ?_ ?_
  · intro K hK h _
    have := card_le_card hK
    omega
  · intro K hK h _
    have := card_le_card hK
    omega
  · intro K hK _ h _
    have := card_le_card hK
    omega

/-- If a good colouring of `G - C` cannot be finished on the clique-like set `C`, all of `C` sees
one further colour. -/
theorem obstr (hG : ChildMinimal G) {C S : Finset V} {g : V → ℕ} (hg : Good G g (univ \ C))
    (P : Finset ℕ) (hP : P.card + C.card ≤ 8) (hS : ∀ s ∈ S, g s ∈ P)
    (h1 : ∀ c ∈ C, (anchors G (univ \ C) c \ S).card ≤ 1) :
    ∃ d, d ∉ P ∧ ∀ c ∈ C, ∃ t, t ∉ C ∧ t ∉ S ∧ G.Adj c t ∧ g t = d := by
  have h2 : ∀ c ∈ C, (seen G g (univ \ C) c \ P).card ≤ 1 := by
    intro c hc
    refine (card_le_card (t := (anchors G (univ \ C) c \ S).image g) ?_).trans
      (card_image_le.trans (h1 c hc))
    intro a ha
    obtain ⟨ha1, ha2⟩ := mem_sdiff.mp ha
    obtain ⟨t, ht, hct, rfl⟩ := mem_seen.mp ha1
    exact mem_image.mpr ⟨t, mem_sdiff.mpr ⟨mem_anchors.mpr ⟨ht, hct⟩, fun h => ha2 (hS t h)⟩, rfl⟩
  rcases extend_clique hg disjoint_sdiff P hP h2 with ⟨c', -, hc'⟩ | ⟨d, hd, h⟩
  · rw [sdiff_union_of_subset (subset_univ C)] at hc'
    exact (no_good hG hc').elim
  · refine ⟨d, hd, fun c hc => ?_⟩
    obtain ⟨t, ht, hct, he⟩ := mem_seen.mp (h c hc)
    exact ⟨t, (mem_sdiff.mp ht).2, fun h => hd (he ▸ hS t h), hct, he⟩

/-- Merge `S` and ask for different colours on `z₁`, `z₂`, each of which has a neighbour in the
uncoloured set `C`.  This fails only for one of two clique obstructions. -/
theorem sep (hG : ChildMinimal G) {C S : Finset V} {z₁ z₂ c₁ c₂ : V} (hz₁ : z₁ ∉ C) (hz₂ : z₂ ∉ C)
    (hS₁ : z₁ ∉ S) (hS₂ : z₂ ∉ S) (hne : z₁ ≠ z₂) (hSC : Disjoint S C) (iS : Indep G S)
    (hc₁ : c₁ ∈ C) (h₁ : G.Adj c₁ z₁) (hc₂ : c₂ ∈ C) (h₂ : G.Adj c₂ z₂)
    (hn : (nb G ((univ \ C) \ S) S).card ≤ 9) (hn' : S.card ≤ 9) :
    (∃ c, Good G c (univ \ C) ∧ (∀ u ∈ S, ∀ v ∈ S, c u = c v) ∧ c z₁ ≠ c z₂) ∨
    (∃ A ⊆ (univ \ C) \ S, A.card = 7 ∧ CliqueOn G A ∧ ∀ a ∈ A, G.Adj a z₁ ∧ G.Adj a z₂) ∨
    ∃ K ⊆ nb G ((univ \ C) \ S) S, K.card = 8 ∧ CliqueOn G (K.erase z₁) ∧
      CliqueOn G (K.erase z₂) := by
  classical
  by_contra hno
  simp only [not_or] at hno
  obtain ⟨no1, no2, no3⟩ := hno
  let G₁ : SimpleGraph V := G ⊔ SimpleGraph.edge z₁ z₂
  have adj : ∀ a b, G₁.Adj a b ↔ G.Adj a b ∨ ((a = z₁ ∧ b = z₂ ∨ a = z₂ ∧ b = z₁) ∧ a ≠ b) := by
    intro a b
    simp only [G₁, SimpleGraph.sup_adj, SimpleGraph.edge_adj]
  have old : ∀ a b, G₁.Adj a b → a ≠ z₁ ∨ b ≠ z₂ → a ≠ z₂ ∨ b ≠ z₁ → G.Adj a b := by
    intro a b h h1 h2
    rw [adj] at h
    tauto
  have hnb : nb G₁ ((univ \ C) \ S) S = nb G ((univ \ C) \ S) S := by
    ext v
    simp only [mem_nb]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨s, hs, h⟩
      exact ⟨s, hs, old s v h (Or.inl fun e => hS₁ (e ▸ hs)) (Or.inl fun e => hS₂ (e ▸ hs))⟩
    · rintro ⟨s, hs, h⟩
      exact ⟨s, hs, (adj s v).mpr (Or.inl h)⟩
  have er₁ : ∀ K, CliqueOn G₁ K → CliqueOn G (K.erase z₁) := by
    intro K hK a ha b hb hab
    exact old a b (hK a (mem_erase.mp ha).2 b (mem_erase.mp hb).2 hab)
      (Or.inl (mem_erase.mp ha).1) (Or.inr (mem_erase.mp hb).1)
  have er₂ : ∀ K, CliqueOn G₁ K → CliqueOn G (K.erase z₂) := by
    intro K hK a ha b hb hab
    exact old a b (hK a (mem_erase.mp ha).2 b (mem_erase.mp hb).2 hab)
      (Or.inr (mem_erase.mp hb).1) (Or.inl (mem_erase.mp ha).1)
  have hm := merge hG G₁ (fun a b h => (adj a b).mpr (Or.inl h)) (R := univ \ C) (S := S) (T := ∅) ?_ (empty_subset _)
    (disjoint_empty_right S) ?_ indep_empty (Or.inl ?_) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · obtain ⟨c, hc, hcS, -⟩ := hm
    refine no1 ⟨c, ⟨hc.1, fun u hu v hv huv => hc.2 u hu v hv ((adj u v).mpr (Or.inl huv))⟩,
      hcS, ?_⟩
    exact hc.2 z₁ (by simp [hz₁]) z₂ (by simp [hz₂]) ((adj _ _).mpr (Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩))
  · intro s hs
    exact mem_sdiff.mpr ⟨mem_univ s, Finset.disjoint_left.mp hSC hs⟩
  · intro a ha b hb hab
    exact iS a ha b hb (old a b hab (Or.inl fun e => hS₁ (e ▸ ha)) (Or.inl fun e => hS₂ (e ▸ ha)))
  · intro h
    have : c₁ ∈ univ \ C := by rw [h]; exact mem_univ _
    exact (mem_sdiff.mp this).2 hc₁
  · -- degrees: `z₁` and `z₂` lose a neighbour in `C`
    intro v _ _ _
    have h3 := deg_compl hG C v
    have key : ∀ z z' c, c ∈ C → G.Adj c z → v = z → (∀ u, G₁.Adj v u → G.Adj v u ∨ u = z') →
        degIn G₁ (univ \ C) v ≤ 9 := by
      rintro z z' c hc hcz rfl hu
      have h4 : 0 < degIn G C v := degIn_pos_iff.mpr ⟨c, hc, hcz.symm⟩
      have h5 : degIn G₁ (univ \ C) v ≤ degIn G (univ \ C) v + 1 := by
        refine (card_le_card (t := insert z' (anchors G (univ \ C) v)) ?_).trans
          (card_insert_le _ _)
        intro u hu'
        obtain ⟨h6, h7⟩ := mem_anchors.mp hu'
        rcases hu u h7 with h8 | h8
        · exact mem_insert_of_mem (mem_anchors.mpr ⟨h6, h8⟩)
        · exact mem_insert.mpr (Or.inl h8)
      omega
    by_cases e1 : v = z₁
    · refine key z₁ z₂ c₁ hc₁ h₁ e1 fun u h => ?_
      rw [adj] at h; subst e1; tauto
    · by_cases e2 : v = z₂
      · refine key z₂ z₁ c₂ hc₂ h₂ e2 fun u h => ?_
        rw [adj] at h; subst e2; tauto
      · refine (card_le_card (t := anchors G (univ \ C) v) ?_).trans
          (show degIn G (univ \ C) v ≤ 9 by omega)
        intro u hu'
        obtain ⟨h6, h7⟩ := mem_anchors.mp hu'
        exact mem_anchors.mpr ⟨h6, old v u h7 (Or.inl e1) (Or.inl e2)⟩
  · rw [union_empty, hnb, card_empty]; omega
  · rw [union_empty, nb_empty, card_empty]; omega
  · intro K hK hc hcl
    rw [union_empty] at hK
    by_cases h3 : z₁ ∈ K
    · by_cases h4 : z₂ ∈ K
      · refine no2 ⟨(K.erase z₁).erase z₂, ?_, ?_, ?_, ?_⟩
        · exact (erase_subset _ _).trans ((erase_subset _ _).trans hK)
        · rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm, h4⟩), card_erase_of_mem h3, hc]
        · exact clique_mono (er₁ K hcl) (erase_subset _ _)
        · intro a ha
          obtain ⟨h5, h6⟩ := mem_erase.mp ha
          obtain ⟨h7, h8⟩ := mem_erase.mp h6
          exact ⟨er₂ K hcl a (mem_erase.mpr ⟨h5, h8⟩) z₁ (mem_erase.mpr ⟨hne, h3⟩) h7,
            er₁ K hcl a h6 z₂ (mem_erase.mpr ⟨hne.symm, h4⟩) h5⟩
      · have := er₂ K hcl
        rw [erase_eq_of_notMem h4] at this
        exact no_K9 hG hc this
    · have := er₁ K hcl
      rw [erase_eq_of_notMem h3] at this
      exact no_K9 hG hc this
  · intro K hK hc hcl
    rw [union_empty, hnb] at hK
    exact no3 ⟨K, hK, hc, er₁ K hcl, er₂ K hcl⟩
  · intro K hK hc _
    rw [nb_empty, subset_empty] at hK
    rw [hK, card_empty] at hc; omega
  · intro K _ hK hc _
    rw [nb_empty, subset_empty] at hK
    rw [hK, card_empty] at hc; omega

/-! ### No 9-set with few missing edges -/

omit [Fintype V] [DecidableEq V] in
theorem subset_anchors {X S : Finset V} {v : V} (h : S ⊆ X) (ha : ∀ s ∈ S, G.Adj v s) :
    S ⊆ anchors G X v :=
  fun s hs => mem_anchors.mpr ⟨h hs, ha s hs⟩

/-- Two vertices joined to a 7-clique: impossible in a mule (Cranston–Rabern, Lemma 2.5, at
`Δ = 9`: no `K₉` minus an edge). -/
theorem no_K9_minus_edge (hG : ChildMinimal G) {C : Finset V} {x y : V} (hC : C.card = 7)
    (hcl : CliqueOn G C) (hxy : x ≠ y) (hx : ∀ c ∈ C, G.Adj c x) (hy : ∀ c ∈ C, G.Adj c y) :
    False := by
  classical
  -- two adjacent vertices joined to a 7-clique give `K₉`
  have K9 : ∀ (A : Finset V) (a b : V), A.card = 7 → CliqueOn G A → (∀ c ∈ A, G.Adj c a) →
      (∀ c ∈ A, G.Adj c b) → ¬ G.Adj a b := by
    intro A a b hA hAc ha hb hab
    have h1 : CliqueOn G (insert b A) := clique_insert hAc hb
    have h2 : CliqueOn G (insert a (insert b A)) := clique_insert h1 (by
      intro c hc
      rcases mem_insert.mp hc with rfl | hc
      · exact hab.symm
      · exact ha c hc)
    refine no_K9 hG ?_ h2
    rw [card_insert_of_notMem, card_insert_of_notMem (notMem_of_adj hb), hA]
    intro h
    rcases mem_insert.mp h with h | h
    · exact hab.ne h
    · exact notMem_of_adj ha h
  have nxy := K9 C x y hC hcl hx hy
  have xC := notMem_of_adj hx
  have yC := notMem_of_adj hy
  have dx : degIn G (univ \ C) x ≤ 2 := by
    have h1 := deg_compl hG C x
    have h2 := le_degIn_of_subset (G := G) (Subset.refl C) fun c hc => (hx c hc).symm
    omega
  have dy : degIn G (univ \ C) y ≤ 2 := by
    have h1 := deg_compl hG C y
    have h2 := le_degIn_of_subset (G := G) (Subset.refl C) fun c hc => (hy c hc).symm
    omega
  have sub : ({x, y} : Finset V) ⊆ univ \ C := by
    intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl <;> simp [xC, yC]
  have out : ∀ c ∈ C, (anchors G (univ \ C) c \ {x, y}).card ≤ 1 := by
    intro c hc
    have h1 := deg_compl hG C c
    have h2 := clique_degIn hcl hc
    have h3 : ({x, y} : Finset V) ⊆ anchors G (univ \ C) c := subset_anchors sub (by
      intro s hs
      simp only [mem_insert, mem_singleton] at hs
      rcases hs with rfl | rfl
      · exact hx c hc
      · exact hy c hc)
    rw [card_sdiff_of_subset h3, card_pair hxy]
    unfold degIn at h1
    unfold degIn at h2
    omega
  have uniq : ∀ c ∈ C, ∀ t t', t ∉ C → t' ∉ C → t ∉ ({x, y} : Finset V) →
      t' ∉ ({x, y} : Finset V) → G.Adj c t → G.Adj c t' → t = t' := by
    intro c hc t t' h1 h2 h3 h4 h5 h6
    exact card_le_one.mp (out c hc) t
      (mem_sdiff.mpr ⟨mem_anchors.mpr ⟨by simp [h1], h5⟩, h3⟩) t'
      (mem_sdiff.mpr ⟨mem_anchors.mpr ⟨by simp [h2], h6⟩, h4⟩)
  have key : ∀ g, Good G g (univ \ C) → g x = g y → ∃ d, d ≠ g x ∧ ∀ c ∈ C, ∃ t, t ∉ C ∧
      t ∉ ({x, y} : Finset V) ∧ G.Adj c t ∧ g t = d := by
    intro g hg hgxy
    obtain ⟨d, hd, h⟩ := obstr hG (S := {x, y}) hg {g x} (by rw [card_singleton]; omega)
      (by intro s hs; simp only [mem_insert, mem_singleton] at hs ⊢
          rcases hs with rfl | rfl
          · rfl
          · exact hgxy.symm) out
    exact ⟨d, fun e => hd (mem_singleton.mpr e), h⟩
  -- any two outside neighbours of `C` are again joined to a 7-clique outside `C`
  have pairs : ∀ c₁ ∈ C, ∀ c₂ ∈ C, ∀ z₁ z₂, z₁ ∉ C → z₂ ∉ C → z₁ ∉ ({x, y} : Finset V) →
      z₂ ∉ ({x, y} : Finset V) → G.Adj c₁ z₁ → G.Adj c₂ z₂ → z₁ ≠ z₂ →
      ∃ A ⊆ univ \ C, A.card = 7 ∧ CliqueOn G A ∧ ∀ a ∈ A, G.Adj a z₁ ∧ G.Adj a z₂ := by
    intro c₁ hc₁ c₂ hc₂ z₁ z₂ h1 h2 h3 h4 h5 h6 hne
    have hn : (nb G ((univ \ C) \ {x, y}) {x, y}).card ≤ 4 := by
      have a1 := card_le_card (nb_mono (G := G) (S := {x, y})
        (sdiff_subset (s := univ \ C) (t := {x, y})))
      have a2 := nb_pair_le (G := G) (X := univ \ C) (x := x) (y := y)
      omega
    rcases sep hG h1 h2 h3 h4 hne (disjoint_of_subset_left sub sdiff_disjoint) (indep_pair nxy)
      hc₁ h5 hc₂ h6 (by omega) (by rw [card_pair hxy]; omega) with
      ⟨g, hg, hgS, hgz⟩ | ⟨A, hA, hA7, hAc, hAz⟩ | ⟨K, hK, hK8, -⟩
    · obtain ⟨d, -, hd⟩ := key g hg (hgS x (by simp) y (by simp))
      obtain ⟨t₁, a1, a2, a3, a4⟩ := hd c₁ hc₁
      obtain ⟨t₂, b1, b2, b3, b4⟩ := hd c₂ hc₂
      rw [uniq c₁ hc₁ t₁ z₁ a1 h1 a2 h3 a3 h5] at a4
      rw [uniq c₂ hc₂ t₂ z₂ b1 h2 b2 h4 b3 h6] at b4
      exact absurd (a4.trans b4.symm) hgz
    · exact ⟨A, hA.trans sdiff_subset, hA7, hAc, hAz⟩
    · have := card_le_card hK
      omega
  have nbxy : (nb G (univ \ C) {x, y}).card ≤ 6 := by
    have := nb_pair_le (G := G) (X := univ \ C) (x := x) (y := y)
    omega
  obtain ⟨g, hg, hgS, -⟩ := merge_small hG sub (empty_subset _) (disjoint_empty_right _)
    (indep_pair nxy) indep_empty (by rw [card_pair hxy]) (by rw [card_pair hxy]; omega)
    (by simp) nbxy (by simp [nb_empty])
  obtain ⟨d, -, hd⟩ := key g hg (hgS x (by simp) y (by simp))
  choose! t ht1 ht2 ht3 _ using hd
  obtain ⟨c₀, hc₀⟩ : C.Nonempty := card_pos.mp (by omega)
  by_cases hall : ∀ c ∈ C, G.Adj c (t c₀)
  · -- one common outside neighbour `z`: merge `x`, `y`, `z`
    obtain ⟨z, hz⟩ : ∃ z, z = t c₀ := ⟨_, rfl⟩
    rw [← hz] at hall
    have zC : z ∉ C := hz ▸ ht1 c₀ hc₀
    have zxy : z ∉ ({x, y} : Finset V) := hz ▸ ht2 c₀ hc₀
    have nxz := K9 C x z hC hcl hx hall
    have nyz := K9 C y z hC hcl hy hall
    have dz : degIn G (univ \ C) z ≤ 2 := by
      have h1 := deg_compl hG C z
      have h2 := le_degIn_of_subset (G := G) (Subset.refl C) fun c hc => (hall c hc).symm
      omega
    have c3 : (insert z ({x, y} : Finset V)).card = 3 := by
      rw [card_insert_of_notMem zxy, card_pair hxy]
    have hi : Indep G (insert z {x, y}) := (indep_pair nxy).insert_of (by
      intro u hu h
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact nxz h.symm
      · exact nyz h.symm)
    have hn : (nb G (univ \ C) (insert z {x, y})).card ≤ 6 := by
      have h1 : nb G (univ \ C) (insert z {x, y}) =
          anchors G (univ \ C) z ∪ nb G (univ \ C) {x, y} := by
        unfold nb; rw [biUnion_insert]
      rw [h1]
      refine (card_union_le _ _).trans ?_
      have h2 := nb_pair_le (G := G) (X := univ \ C) (x := x) (y := y)
      unfold degIn at h2 dz dx dy
      omega
    obtain ⟨g, hg, hgS, -⟩ := merge_small hG (insert_subset (by simp [zC]) sub) (empty_subset _)
      (disjoint_empty_right _) hi indep_empty (by omega) (by omega)
      (by simp) hn (by simp [nb_empty])
    obtain ⟨d, hdx, hd⟩ := key g hg (hgS x (by simp) y (by simp))
    obtain ⟨t', a1, a2, a3, a4⟩ := hd c₀ hc₀
    rw [uniq c₀ hc₀ t' z a1 zC a2 zxy a3 (hall c₀ hc₀)] at a4
    exact hdx (a4.symm.trans (hgS z (by simp) x (by simp)))
  · push Not at hall
    obtain ⟨c₁, hc₁, hn1⟩ := hall
    let N := C.image t
    have hN : ∀ z ∈ N, degIn G C z ≤ 2 := by
      intro z hz
      obtain ⟨c, hc, rfl⟩ := mem_image.mp hz
      obtain ⟨c', hc', hne⟩ : ∃ c' ∈ C, t c ≠ t c' := by
        by_cases e : t c = t c₀
        · exact ⟨c₁, hc₁, fun h => hn1 (by rw [← e, h]; exact ht3 c₁ hc₁)⟩
        · exact ⟨c₀, hc₀, e⟩
      obtain ⟨A, hA, hA7, -, hAz⟩ := pairs c hc c' hc' (t c) (t c') (ht1 c hc) (ht1 c' hc')
        (ht2 c hc) (ht2 c' hc') (ht3 c hc) (ht3 c' hc') hne
      have h1 := le_degIn_of_subset (G := G) hA fun a ha => (hAz a ha).1.symm
      have h2 := deg_compl hG C (t c)
      omega
    have hN4 : 4 ≤ N.card := by
      have h1 : C ⊆ N.biUnion (anchors G C) := fun c hc => mem_biUnion.mpr
        ⟨t c, mem_image_of_mem t hc, mem_anchors.mpr ⟨hc, (ht3 c hc).symm⟩⟩
      have h2 := (card_le_card h1).trans (card_biUnion_le_card_mul _ _ 2 hN)
      omega
    obtain ⟨z₁, hz₁⟩ : N.Nonempty := card_pos.mp (by omega)
    obtain ⟨z₂, hz₂, z₃, hz₃, z₄, hz₄, e23, e24, e34⟩ := two_lt_card.mp
      (show 2 < (N.erase z₁).card by rw [card_erase_of_mem hz₁]; omega)
    have P : ∀ z ∈ N.erase z₁, ∃ A ⊆ univ \ C, A.card = 7 ∧ CliqueOn G A ∧
        ∀ a ∈ A, G.Adj a z₁ ∧ G.Adj a z := by
      intro z hz
      obtain ⟨hne, hz⟩ := mem_erase.mp hz
      obtain ⟨c, hc, rfl⟩ := mem_image.mp hz
      obtain ⟨c', hc', rfl⟩ := mem_image.mp hz₁
      exact pairs c' hc' c hc _ _ (ht1 c' hc') (ht1 c hc) (ht2 c' hc') (ht2 c hc) (ht3 c' hc')
        (ht3 c hc) hne.symm
    have d1 : degIn G (univ \ C) z₁ ≤ 8 := by
      obtain ⟨c, hc, rfl⟩ := mem_image.mp hz₁
      have h1 : 0 < degIn G C (t c) := degIn_pos_iff.mpr ⟨c, hc, (ht3 c hc).symm⟩
      have h2 := deg_compl hG C (t c)
      omega
    have NA : ∀ z ∈ N.erase z₁, ¬ G.Adj z₁ z := by
      intro z hz
      obtain ⟨A, -, hA7, hAc, hAz⟩ := P z hz
      exact K9 A z₁ z hA7 hAc (fun a ha => (hAz a ha).1) (fun a ha => (hAz a ha).2)
    obtain ⟨A₂, s2, q2, cl2, j2⟩ := P z₂ hz₂
    obtain ⟨A₃, s3, q3, -, j3⟩ := P z₃ hz₃
    obtain ⟨A₄, s4, q4, -, j4⟩ := P z₄ hz₄
    have u2 := subset_anchors s2 fun a ha => (j2 a ha).1.symm
    have u3 := subset_anchors s3 fun a ha => (j3 a ha).1.symm
    have u4 := subset_anchors s4 fun a ha => (j4 a ha).1.symm
    obtain ⟨w, hw⟩ : ((A₂ ∩ A₃) ∩ A₄).Nonempty := by
      refine card_pos.mp ?_
      have h1 := card_union_add_card_inter A₂ A₃
      have h2 := card_union_add_card_inter (A₂ ∩ A₃) A₄
      have h3 := card_le_card (union_subset u2 u3)
      have h4 := card_le_card (union_subset (inter_subset_left.trans u2 : A₂ ∩ A₃ ⊆ _) u4)
      unfold degIn at d1
      omega
    obtain ⟨hw23, hw4⟩ := mem_inter.mp hw
    obtain ⟨hw2, hw3⟩ := mem_inter.mp hw23
    have m1 : ∀ z ∈ N.erase z₁, z ∉ A₂.erase w := fun z hz h =>
      NA z hz (j2 z (mem_erase.mp h).2).1.symm
    have m2 : z₁ ∉ A₂.erase w := fun h => G.loopless.irrefl _ (j2 z₁ (mem_erase.mp h).2).1
    have ten : (insert z₁ (insert z₂ (insert z₃ (insert z₄ (A₂.erase w))))).card = 10 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
        card_insert_of_notMem (m1 z₄ hz₄), card_erase_of_mem hw2, q2]
      · simp only [mem_insert, not_or]; exact ⟨e34, m1 z₃ hz₃⟩
      · simp only [mem_insert, not_or]; exact ⟨e23, e24, m1 z₂ hz₂⟩
      · simp only [mem_insert, not_or]
        exact ⟨(mem_erase.mp hz₂).1.symm, (mem_erase.mp hz₃).1.symm, (mem_erase.mp hz₄).1.symm, m2⟩
    have h1 := le_degIn_of_subset (G := G) (v := w)
      (subset_univ (insert z₁ (insert z₂ (insert z₃ (insert z₄ (A₂.erase w)))))) (by
        intro v hv
        simp only [mem_insert] at hv
        rcases hv with rfl | rfl | rfl | rfl | hv
        · exact (j2 w hw2).1
        · exact (j2 w hw2).2
        · exact (j3 w hw3).2
        · exact (j4 w hw4).2
        · exact cl2 w hw2 v (mem_erase.mp hv).2 (mem_erase.mp hv).1.symm)
    rw [ten, degIn_univ] at h1
    have := hG.degree_le w
    omega

/-- A 6-clique joined to two disjoint nonadjacent pairs is impossible. -/
theorem no_K6_two_pairs (hG : ChildMinimal G) {C : Finset V} (hC : C.card = 6) (hcl : CliqueOn G C)
    {p q r s : V} (hp : ∀ c ∈ C, G.Adj c p) (hq : ∀ c ∈ C, G.Adj c q) (hr : ∀ c ∈ C, G.Adj c r)
    (hs : ∀ c ∈ C, G.Adj c s) (npq : ¬ G.Adj p q) (nrs : ¬ G.Adj r s) (pq : p ≠ q) (pr : p ≠ r)
    (ps : p ≠ s) (qr : q ≠ r) (qs : q ≠ s) (rs : r ≠ s) : False := by
  have d : ∀ v, (∀ c ∈ C, G.Adj c v) → degIn G (univ \ C) v ≤ 3 := by
    intro v hv
    have h1 := deg_compl hG C v
    have h2 := le_degIn_of_subset (G := G) (Subset.refl C) fun c hc => (hv c hc).symm
    omega
  have four : ({p, q, r, s} : Finset V).card = 4 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_pair rs]
    · simp [qr, qs]
    · simp [pq, pr, ps]
  have mem : ∀ v, (∀ c ∈ C, G.Adj c v) → v ∈ univ \ C := fun v hv => by
    simp [notMem_of_adj hv]
  have sub1 : ({p, q} : Finset V) ⊆ univ \ C :=
    insert_subset (mem p hp) (singleton_subset_iff.mpr (mem q hq))
  have sub2 : ({r, s} : Finset V) ⊆ univ \ C :=
    insert_subset (mem r hr) (singleton_subset_iff.mpr (mem s hs))
  have n1 := nb_pair_le (G := G) (X := univ \ C) (x := p) (y := q)
  have n2 := nb_pair_le (G := G) (X := univ \ C) (x := r) (y := s)
  have dp := d p hp
  have dq := d q hq
  have dr := d r hr
  have ds := d s hs
  have dis : Disjoint ({p, q} : Finset V) {r, s} := by
    simp [pr.symm, ps.symm, qr.symm, qs.symm]
  obtain ⟨g, hg, g1, g2⟩ := merge_small hG sub1 sub2 dis (indep_pair npq) (indep_pair nrs)
    (by rw [card_pair pq]) (by rw [card_pair pq]; omega) (by rw [card_pair rs]; omega)
    (by omega) (by omega)
  have empt : ∀ c ∈ C, anchors G (univ \ C) c \ {p, q, r, s} = ∅ := by
    intro c hc
    have h1 := deg_compl hG C c
    have h2 := clique_degIn hcl hc
    have h3 : ({p, q, r, s} : Finset V) ⊆ anchors G (univ \ C) c := by
      intro v hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact mem_anchors.mpr ⟨mem _ hp, hp c hc⟩
      · exact mem_anchors.mpr ⟨mem _ hq, hq c hc⟩
      · exact mem_anchors.mpr ⟨mem _ hr, hr c hc⟩
      · exact mem_anchors.mpr ⟨mem _ hs, hs c hc⟩
    have h4 := card_le_card h3
    rw [← card_eq_zero, card_sdiff_of_subset h3]
    unfold degIn at h1
    unfold degIn at h2
    omega
  obtain ⟨e, -, he⟩ := obstr hG (S := {p, q, r, s}) hg {g p, g r}
    (by have := card_le_two (a := g p) (b := g r); omega)
    (by
      intro v hv
      simp only [mem_insert, mem_singleton] at hv ⊢
      rcases hv with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inl (g1 _ (by simp) _ (by simp))
      · exact Or.inr rfl
      · exact Or.inr (g2 _ (by simp) _ (by simp)))
    (fun c hc => by rw [empt c hc]; simp)
  obtain ⟨c₀, hc₀⟩ : C.Nonempty := card_pos.mp (by omega)
  obtain ⟨t, h1, h2, h3, -⟩ := he c₀ hc₀
  have : t ∈ anchors G (univ \ C) c₀ \ {p, q, r, s} :=
    mem_sdiff.mpr ⟨mem_anchors.mpr ⟨by simp [h1], h3⟩, h2⟩
  rw [empt c₀ hc₀] at this
  exact notMem_empty t this

/-- A 6-clique joined to three further vertices is impossible: Cranston–Rabern, Lemmas 2.5, 2.8
and 2.9 at `Δ = 9` together. -/
theorem no_K6_join_three (hG : ChildMinimal G) {C : Finset V} (hC : C.card = 6) (hcl : CliqueOn G C)
    {p q r : V} (hp : ∀ c ∈ C, G.Adj c p) (hq : ∀ c ∈ C, G.Adj c q) (hr : ∀ c ∈ C, G.Adj c r)
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) : False := by
  classical
  -- among vertices joined to `C`, none is adjacent to two others
  have T3 : ∀ u v w : V, (∀ c ∈ C, G.Adj c u) → (∀ c ∈ C, G.Adj c v) → (∀ c ∈ C, G.Adj c w) →
      v ≠ w → G.Adj u v → ¬ G.Adj u w := by
    intro u v w hu hv hw hvw huv huw
    refine no_K9_minus_edge hG (C := insert u C) (x := v) (y := w) ?_ (clique_insert hcl hu) hvw
      ?_ ?_
    · rw [card_insert_of_notMem (notMem_of_adj hu), hC]
    · intro c hc
      rcases mem_insert.mp hc with rfl | hc
      · exact huv
      · exact hv c hc
    · intro c hc
      rcases mem_insert.mp hc with rfl | hc
      · exact huw
      · exact hw c hc
  obtain ⟨x, y, b, hx, hy, hb, xy, xb, yb, nxy, nxb⟩ : ∃ x y b : V, (∀ c ∈ C, G.Adj c x) ∧
      (∀ c ∈ C, G.Adj c y) ∧ (∀ c ∈ C, G.Adj c b) ∧ x ≠ y ∧ x ≠ b ∧ y ≠ b ∧ ¬ G.Adj x y ∧
      ¬ G.Adj x b := by
    by_cases h1 : G.Adj p q
    · exact ⟨r, p, q, hr, hp, hq, pr.symm, qr.symm, pq, fun h => T3 p q r hp hq hr qr h1 h.symm,
        fun h => T3 q p r hq hp hr pr h1.symm h.symm⟩
    · by_cases h2 : G.Adj p r
      · exact ⟨q, p, r, hq, hp, hr, pq.symm, qr, pr, fun h => h1 h.symm,
          fun h => T3 r p q hr hp hq pq h2.symm h.symm⟩
      · exact ⟨p, q, r, hp, hq, hr, pq, pr, qr, h1, h2⟩
  have mem : ∀ v, (∀ c ∈ C, G.Adj c v) → v ∈ univ \ C := fun v hv => by
    simp [notMem_of_adj hv]
  have d : ∀ v, (∀ c ∈ C, G.Adj c v) → degIn G (univ \ C) v ≤ 3 := by
    intro v hv
    have h1 := deg_compl hG C v
    have h2 := le_degIn_of_subset (G := G) (Subset.refl C) fun c hc => (hv c hc).symm
    omega
  have dx := d x hx
  have dy := d y hy
  have sub : ({x, y} : Finset V) ⊆ univ \ C :=
    insert_subset (mem x hx) (singleton_subset_iff.mpr (mem y hy))
  have nbxy := nb_pair_le (G := G) (X := univ \ C) (x := x) (y := y)
  have three : ({x, y, b} : Finset V).card = 3 := by
    rw [card_insert_of_notMem, card_pair yb]; simp [xy, xb]
  have out : ∀ c ∈ C, (anchors G (univ \ C) c \ {x, y, b}).card ≤ 1 := by
    intro c hc
    have h1 := deg_compl hG C c
    have h2 := clique_degIn hcl hc
    have h3 : ({x, y, b} : Finset V) ⊆ anchors G (univ \ C) c := by
      intro v hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact mem_anchors.mpr ⟨mem _ hx, hx c hc⟩
      · exact mem_anchors.mpr ⟨mem _ hy, hy c hc⟩
      · exact mem_anchors.mpr ⟨mem _ hb, hb c hc⟩
    rw [card_sdiff_of_subset h3, three]
    unfold degIn at h1
    unfold degIn at h2
    omega
  have uniq : ∀ c ∈ C, ∀ t t', t ∉ C → t' ∉ C → t ∉ ({x, y, b} : Finset V) →
      t' ∉ ({x, y, b} : Finset V) → G.Adj c t → G.Adj c t' → t = t' := by
    intro c hc t t' h1 h2 h3 h4 h5 h6
    exact card_le_one.mp (out c hc) t
      (mem_sdiff.mpr ⟨mem_anchors.mpr ⟨by simp [h1], h5⟩, h3⟩) t'
      (mem_sdiff.mpr ⟨mem_anchors.mpr ⟨by simp [h2], h6⟩, h4⟩)
  have key : ∀ g, Good G g (univ \ C) → g x = g y → ∃ d, ∀ c ∈ C, ∃ t, t ∉ C ∧
      t ∉ ({x, y, b} : Finset V) ∧ G.Adj c t ∧ g t = d := by
    intro g hg hgxy
    obtain ⟨d, -, h⟩ := obstr hG (S := {x, y, b}) hg {g x, g b}
      (by have := card_le_two (a := g x) (b := g b); omega)
      (by intro s hs; simp only [mem_insert, mem_singleton] at hs ⊢
          rcases hs with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inl hgxy.symm
          · exact Or.inr rfl) out
    exact ⟨d, h⟩
  obtain ⟨g, hg, hgS, -⟩ := merge_small hG sub (empty_subset _) (disjoint_empty_right _)
    (indep_pair nxy) indep_empty (by rw [card_pair xy]) (by rw [card_pair xy]; omega)
    (by simp) (by omega) (by simp [nb_empty])
  obtain ⟨e, hd⟩ := key g hg (hgS x (by simp) y (by simp))
  choose! t ht1 ht2 ht3 _ using hd
  obtain ⟨c₀, hc₀⟩ : C.Nonempty := card_pos.mp (by omega)
  by_cases hall : ∀ c ∈ C, G.Adj c (t c₀)
  · obtain ⟨z, hz⟩ : ∃ z, z = t c₀ := ⟨_, rfl⟩
    rw [← hz] at hall
    have zxy : z ∉ ({x, y, b} : Finset V) := hz ▸ ht2 c₀ hc₀
    simp only [mem_insert, mem_singleton, not_or] at zxy
    obtain ⟨zx, zy, zb⟩ := zxy
    by_cases h : G.Adj b z
    · exact no_K6_two_pairs hG hC hcl hx hb hy hall nxb
        (fun h' => T3 z b y hall hb hy yb.symm h.symm h'.symm) xb xy (Ne.symm zx) yb.symm
        (Ne.symm zb) (Ne.symm zy)
    · exact no_K6_two_pairs hG hC hcl hx hy hb hall nxy h xy xb (Ne.symm zx) yb (Ne.symm zy)
        (Ne.symm zb)
  · push Not at hall
    obtain ⟨c₁, hc₁, hn1⟩ := hall
    have hne : t c₀ ≠ t c₁ := fun h => hn1 (h ▸ ht3 c₁ hc₁)
    have a0 : t c₀ ∉ ({x, y} : Finset V) := fun h => ht2 c₀ hc₀ (by
      simp only [mem_insert, mem_singleton] at h ⊢; tauto)
    have a1 : t c₁ ∉ ({x, y} : Finset V) := fun h => ht2 c₁ hc₁ (by
      simp only [mem_insert, mem_singleton] at h ⊢; tauto)
    have hn := card_le_card (nb_mono (G := G) (S := {x, y})
        (sdiff_subset (s := univ \ C) (t := {x, y})))
    rcases sep hG (ht1 c₀ hc₀) (ht1 c₁ hc₁) a0 a1 hne (disjoint_of_subset_left sub sdiff_disjoint)
      (indep_pair nxy) hc₀ (ht3 c₀ hc₀) hc₁ (ht3 c₁ hc₁) (by omega)
      (by rw [card_pair xy]; omega) with
      ⟨g', hg', hgS', hgz⟩ | ⟨A, -, hA7, hAc, hAz⟩ | ⟨K, hK, hK8, -⟩
    · obtain ⟨d', hd'⟩ := key g' hg' (hgS' x (by simp) y (by simp))
      obtain ⟨t₁, b1, b2, b3, b4⟩ := hd' c₀ hc₀
      obtain ⟨t₂, b5, b6, b7, b8⟩ := hd' c₁ hc₁
      rw [uniq c₀ hc₀ t₁ _ b1 (ht1 c₀ hc₀) b2 (ht2 c₀ hc₀) b3 (ht3 c₀ hc₀)] at b4
      rw [uniq c₁ hc₁ t₂ _ b5 (ht1 c₁ hc₁) b6 (ht2 c₁ hc₁) b7 (ht3 c₁ hc₁)] at b8
      exact hgz (b4.trans b8.symm)
    · exact no_K9_minus_edge hG hA7 hAc hne (fun a ha => (hAz a ha).1) (fun a ha => (hAz a ha).2)
    · have := card_le_card hK
      omega

/-- Two disjoint nonadjacent pairs in a 9-set where every vertex misses at most two others and
at most six vertices miss any. -/
theorem no_nine_two_pairs (hG : ChildMinimal G) {U T : Finset V} (hU : U.card = 9) (hT : T.card ≤ 6)
    (hmiss : ∀ a ∈ U, ∀ b ∈ U, a ≠ b → ¬ G.Adj a b → a ∈ T)
    (h2 : ∀ u ∈ U, 6 ≤ degIn G U u)
    {p q r s : V} (hp : p ∈ U) (hq : q ∈ U) (hr : r ∈ U) (hs : s ∈ U)
    (npq : ¬ G.Adj p q) (nrs : ¬ G.Adj r s) (pq : p ≠ q) (pr : p ≠ r)
    (ps : p ≠ s) (qr : q ≠ r) (qs : q ≠ s) (rs : r ≠ s) : False := by
  classical
  have Fc : ({p, q, r, s} : Finset V).card = 4 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_pair rs]
    · simp [qr, qs]
    · simp [pq, pr, ps]
  obtain ⟨F, hF⟩ : ∃ F : Finset V, F = {p, q, r, s} := ⟨_, rfl⟩
  rw [← hF] at Fc
  have pF : p ∈ F := by simp [hF]
  have qF : q ∈ F := by simp [hF]
  have rF : r ∈ F := by simp [hF]
  have sF : s ∈ F := by simp [hF]
  have FU : F ⊆ U := by
    intro v hv
    rw [hF] at hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> assumption
  have FT : F ⊆ T := by
    intro v hv
    rw [hF] at hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact hmiss _ hp _ hq pq npq
    · exact hmiss _ hq _ hp pq.symm fun h => npq h.symm
    · exact hmiss _ hr _ hs rs nrs
    · exact hmiss _ hs _ hr rs.symm fun h => nrs h.symm
  -- `D₁` is coloured first, `D₂` (adjacent to everything in `U`) last
  obtain ⟨D₁, hD₁⟩ : ∃ D, D = (U ∩ T) \ F := ⟨_, rfl⟩
  obtain ⟨D₂, hD₂⟩ : ∃ D, D = U \ T := ⟨_, rfl⟩
  have e1 : D₁.card + 4 = (U ∩ T).card := by
    have := card_sdiff_add_card_eq_card (subset_inter FU FT)
    rw [hD₁]; omega
  have e2 : D₂.card + (U ∩ T).card = 9 := by
    rw [hD₂, card_sdiff_add_card_inter, hU]
  have e3 : (U ∩ T).card ≤ 6 := (card_le_card inter_subset_right).trans hT
  have D₂U : D₂ ⊆ U := by rw [hD₂]; exact sdiff_subset
  have D₁U : D₁ ⊆ U := by rw [hD₁]; exact sdiff_subset.trans inter_subset_left
  have D₂T : ∀ v ∈ D₂, v ∉ T := fun v hv => (mem_sdiff.mp (hD₂ ▸ hv)).2
  have D₁T : ∀ v ∈ D₁, v ∈ T := fun v hv => (mem_inter.mp (mem_sdiff.mp (hD₁ ▸ hv)).1).2
  have D₁F : ∀ v ∈ D₁, v ∉ F := fun v hv => (mem_sdiff.mp (hD₁ ▸ hv)).2
  have cov : ∀ v ∈ U, v ∈ D₁ ∨ v ∈ D₂ ∨ v ∈ F := by
    intro v hv
    rw [hD₁, hD₂]
    simp only [mem_sdiff, mem_inter]
    tauto
  have full : ∀ v ∈ D₂, ∀ u ∈ U, v ≠ u → G.Adj v u := fun v hv u hu huv => by
    by_contra h
    exact D₂T v hv (hmiss v (D₂U hv) u hu huv h)
  obtain ⟨R, hR⟩ : ∃ R, R = univ \ (D₁ ∪ D₂) := ⟨_, rfl⟩
  have FR : F ⊆ R := by
    intro v hv
    rw [hR]
    refine mem_sdiff.mpr ⟨mem_univ v, fun h => ?_⟩
    rcases mem_union.mp h with h | h
    · exact D₁F v h hv
    · exact D₂T v h (FT hv)
  have dU := fun v => deg_compl hG U v
  have outF : ∀ v ∈ F, degIn G (univ \ U) v ≤ 3 := fun v hv => by
    have := dU v; have := h2 v (FU hv); omega
  -- colour `R` with `p`, `q` alike and `r`, `s` alike
  have RF : R \ ({p, q} ∪ {r, s}) ⊆ univ \ U := by
    intro v hv
    obtain ⟨h1, h3⟩ := mem_sdiff.mp hv
    refine mem_sdiff.mpr ⟨mem_univ v, fun h => ?_⟩
    rw [hR] at h1
    have h4 := (mem_sdiff.mp h1).2
    rcases cov v h with h | h | h
    · exact h4 (mem_union_left _ h)
    · exact h4 (mem_union_right _ h)
    · rw [hF] at h
      simp only [mem_insert, mem_singleton, mem_union] at h h3
      tauto
  have n1 := nb_pair_le (G := G) (X := univ \ U) (x := p) (y := q)
  have n2 := nb_pair_le (G := G) (X := univ \ U) (x := r) (y := s)
  have n3 := card_le_card (nb_mono (G := G) (S := {p, q}) RF)
  have n4 := card_le_card (nb_mono (G := G) (S := {r, s}) RF)
  have op := outF p pF
  have oq := outF q qF
  have or' := outF r rF
  have os := outF s sF
  obtain ⟨g, hg, g1, g2⟩ := merge hG G (fun _ _ h => h) (R := R) (S := {p, q}) (T := {r, s})
    (insert_subset (FR pF) (singleton_subset_iff.mpr (FR qF)))
    (insert_subset (FR rF) (singleton_subset_iff.mpr (FR sF)))
    (by simp [pr.symm, ps.symm, qr.symm, qs.symm]) (indep_pair npq)
    (indep_pair nrs) (Or.inr (by rw [card_pair pq]))
    (fun v _ _ _ => (degIn_le_degree R v).trans (hG.degree_le v))
    (by rw [card_pair rs]; omega) (by rw [card_pair pq]; omega)
    (fun K _ h h' => no_K9 hG h h')
    (fun K hK h _ => by have := card_le_card hK; omega)
    (fun K hK h _ => by have := card_le_card hK; omega)
    (fun K hK _ h _ => by have := card_le_card hK; omega)
  -- colour `D₁` greedily
  have dis1 : Disjoint D₁ R := by
    rw [hR]; exact disjoint_sdiff.mono_left subset_union_left
  obtain ⟨g', hg'e, hg'⟩ := extend_greedy hg dis1 (by
    intro v hv
    have h1 := deg_compl hG D₂ v
    have h3 := le_degIn_of_subset (G := G) (Subset.refl D₂) (v := v) fun u hu =>
      (full u hu v (D₁U hv) fun e => D₂T u hu (e ▸ D₁T v hv)).symm
    have h4 : degIn G (R ∪ D₁) v ≤ degIn G (univ \ D₂) v := by
      refine degIn_mono ?_ v
      intro u hu
      refine mem_sdiff.mpr ⟨mem_univ u, fun h => ?_⟩
      rcases mem_union.mp hu with hu | hu
      · rw [hR] at hu; exact (mem_sdiff.mp hu).2 (mem_union_right _ h)
      · exact D₂T u h (D₁T u hu)
    omega)
  have RD : R ∪ D₁ = univ \ D₂ := by
    ext v
    rw [hR]
    simp only [mem_union, mem_sdiff, mem_univ, true_and, not_or]
    constructor
    · rintro (h | h)
      · exact h.2
      · exact fun h' => D₂T v h' (D₁T v h)
    · intro h; tauto
  rw [RD] at hg'
  -- finish on `D₂`
  have cP : ({g' p, g' r} ∪ D₁.image g').card ≤ 2 + D₁.card :=
    (card_union_le _ _).trans (Nat.add_le_add card_le_two card_image_le)
  have U2 : U \ D₂ = F ∪ D₁ := by
    ext v
    simp only [mem_sdiff, mem_union]
    constructor
    · rintro ⟨h, h'⟩
      rcases cov v h with h | h | h <;> tauto
    · rintro (h | h)
      · exact ⟨FU h, fun h' => D₂T v h' (FT h)⟩
      · exact ⟨D₁U h, fun h' => D₂T v h' (D₁T v h)⟩
  have out : ∀ c ∈ D₂, (anchors G (univ \ D₂) c \ (U \ D₂)).card ≤ 1 := by
    intro c hc
    have h1 : anchors G (univ \ D₂) c \ (U \ D₂) ⊆ anchors G (univ \ U) c := by
      intro v hv
      simp only [mem_sdiff, mem_anchors, mem_univ, true_and] at hv ⊢
      tauto
    have h3 := le_degIn_of_subset (G := G) (erase_subset c U) (v := c) fun u hu =>
      full c hc u (mem_erase.mp hu).2 (mem_erase.mp hu).1.symm
    rw [card_erase_of_mem (D₂U hc), hU] at h3
    have h4 := dU c
    have h5 := card_le_card h1
    unfold degIn at h4
    unfold degIn at h3
    omega
  have gpq : g' q = g' p := by
    rw [hg'e q (FR qF), hg'e p (FR pF)]; exact g1 _ (by simp) _ (by simp)
  have grs : g' s = g' r := by
    rw [hg'e s (FR sF), hg'e r (FR rF)]; exact g2 _ (by simp) _ (by simp)
  have hPin : ∀ v ∈ U \ D₂, g' v ∈ ({g' p, g' r} ∪ D₁.image g' : Finset ℕ) := by
    intro v hv
    rw [U2, hF] at hv
    simp only [mem_union, mem_insert, mem_singleton] at hv ⊢
    rcases hv with (rfl | rfl | rfl | rfl) | h
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inl gpq)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inl (Or.inr grs)
    · exact Or.inr (mem_image_of_mem g' h)
  obtain ⟨d, hd, hcd⟩ := obstr hG (S := U \ D₂) hg' ({g' p, g' r} ∪ D₁.image g') (by omega)
    hPin out
  -- the colour `d` may be given up too: there is one colour to spare
  obtain ⟨d', hd', hcd'⟩ := obstr hG (S := U \ D₂) hg' (insert d ({g' p, g' r} ∪ D₁.image g'))
    (by rw [card_insert_of_notMem hd]; omega) (fun v hv => mem_insert_of_mem (hPin v hv)) out
  obtain ⟨c, hc⟩ : D₂.Nonempty := card_pos.mp (by omega)
  obtain ⟨t, t1, t2, t3, t4⟩ := hcd c hc
  obtain ⟨t', u1, u2, u3, u4⟩ := hcd' c hc
  have : t = t' := card_le_one.mp (out c hc) t
    (mem_sdiff.mpr ⟨mem_anchors.mpr ⟨by simp [t1], t3⟩, t2⟩) t'
    (mem_sdiff.mpr ⟨mem_anchors.mpr ⟨by simp [u1], u3⟩, u2⟩)
  rw [← this, t4] at u4
  exact hd' (u4 ▸ mem_insert_self _ _)

/-- **No 9-set close to a clique.**  A mule has no 9-set in which every vertex misses at most two
others and at most six vertices miss any.  This covers every case "`K₉` minus `E(A)`" in the proof
of Cranston–Rabern, Lemma 2.10. -/
theorem no_nine (hG : ChildMinimal G) {U T : Finset V} (hU : U.card = 9) (hT : T.card ≤ 6)
    (hmiss : ∀ a ∈ U, ∀ b ∈ U, a ≠ b → ¬ G.Adj a b → a ∈ T)
    (h2 : ∀ u ∈ U, 6 ≤ degIn G U u) : False := by
  classical
  by_cases hcl : CliqueOn G U
  · exact no_K9 hG hU hcl
  unfold CliqueOn at hcl
  push Not at hcl
  obtain ⟨x, hx, y, hy, hxy, nxy⟩ := hcl
  -- the third vertex missed by `x` or `y`
  let M : V → V → Finset V := fun v w => U.filter fun u => u ≠ v ∧ u ≠ w ∧ ¬ G.Adj v u
  have hM : ∀ v ∈ U, ∀ w ∈ U, v ≠ w → ¬ G.Adj v w → (M v w).card ≤ 1 := by
    intro v hv w hw hvw nvw
    have h1 : anchors G U v ⊆ ((U.erase v).erase w) \ M v w := by
      intro u hu
      obtain ⟨hu, hvu⟩ := mem_anchors.mp hu
      simp only [M, mem_sdiff, mem_erase, mem_filter, not_and, not_not]
      exact ⟨⟨fun e => nvw (e ▸ hvu), hvu.ne', hu⟩, fun _ _ _ => hvu⟩
    have h3 : M v w ⊆ (U.erase v).erase w := by
      intro u hu
      obtain ⟨h4, h5, h6, -⟩ := mem_filter.mp hu
      exact mem_erase.mpr ⟨h6, mem_erase.mpr ⟨h5, h4⟩⟩
    have h4 := card_le_card h1
    rw [card_sdiff_of_subset h3, card_erase_of_mem (mem_erase.mpr ⟨hvw.symm, hw⟩),
      card_erase_of_mem hv, hU] at h4
    have h5 := h2 v hv
    have h6 := card_le_card h3
    rw [card_erase_of_mem (mem_erase.mpr ⟨hvw.symm, hw⟩), card_erase_of_mem hv, hU] at h6
    unfold degIn at h5
    omega
  have nyx : ¬ G.Adj y x := fun h => nxy h.symm
  have hMx := hM x hx y hy hxy nxy
  have hMy := hM y hy x hx hxy.symm nyx
  by_cases htwo : ∃ a ∈ M x y, ∃ b ∈ M y x, a ≠ b
  · obtain ⟨a, ha, b, hb, hab⟩ := htwo
    obtain ⟨a1, a2, a3, a4⟩ := mem_filter.mp ha
    obtain ⟨b1, b2, b3, b4⟩ := mem_filter.mp hb
    exact no_nine_two_pairs hG hU hT hmiss h2 hx a1 hy b1 a4 b4 a2.symm hxy b3.symm a3 hab b2.symm
  · push Not at htwo
    have hM1 : (M x y ∪ M y x).card ≤ 1 := by
      refine card_le_one.mpr ?_
      intro a ha b hb
      rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
      · exact card_le_one.mp hMx a ha b hb
      · exact htwo a ha b hb
      · exact (htwo b hb a ha).symm
      · exact card_le_one.mp hMy a ha b hb
    have hsub : {x, y} ∪ (M x y ∪ M y x) ⊆ U := by
      refine union_subset (insert_subset hx (singleton_subset_iff.mpr hy))
        (union_subset (filter_subset _ _) (filter_subset _ _))
    obtain ⟨B, hB1, hB2, hB3⟩ := exists_subsuperset_card_eq hsub (n := 3)
      ((card_union_le _ _).trans (by rw [card_pair hxy]; omega)) (by omega)
    -- every missing pair meets `{x, y}` and lies in `B`
    have hBad : ∀ a ∈ U, ∀ b ∈ U, a ≠ b → ¬ G.Adj a b → a ∈ B := by
      intro a ha b hb hab nab
      by_contra haB
      have ax : a ≠ x := fun e => haB (hB1 (by simp [e]))
      have ay : a ≠ y := fun e => haB (hB1 (by simp [e]))
      by_cases bx : b = x
      · subst bx
        exact haB (hB1 (mem_union_right _ (mem_union_left _ (mem_filter.mpr
          ⟨ha, ax, ay, fun h => nab h.symm⟩))))
      · by_cases bY : b = y
        · subst bY
          exact haB (hB1 (mem_union_right _ (mem_union_right _ (mem_filter.mpr
            ⟨ha, ay, ax, fun h => nab h.symm⟩))))
        · exact no_nine_two_pairs hG hU hT hmiss h2 hx hy ha hb nxy nab hxy ax.symm
            (Ne.symm bx) ay.symm (Ne.symm bY) hab
    have full : ∀ c ∈ U \ B, ∀ u ∈ U, c ≠ u → G.Adj c u := by
      intro c hc u hu hcu
      by_contra h
      exact (mem_sdiff.mp hc).2 (hBad c (mem_sdiff.mp hc).1 u hu hcu h)
    obtain ⟨p, q, r, pq, pr, qr, rfl⟩ := card_eq_three.mp hB3
    refine no_K6_join_three hG (C := U \ {p, q, r}) (p := p) (q := q) (r := r)
      (by rw [card_sdiff_of_subset hB2, hU, hB3])
      (fun a ha b hb hab => full a ha b (mem_sdiff.mp hb).1 hab) ?_ ?_ ?_ pq pr qr
    · exact fun c hc => full c hc p (hB2 (by simp)) fun e => (mem_sdiff.mp hc).2 (by simp [e])
    · exact fun c hc => full c hc q (hB2 (by simp)) fun e => (mem_sdiff.mp hc).2 (by simp [e])
    · exact fun c hc => full c hc r (hB2 (by simp)) fun e => (mem_sdiff.mp hc).2 (by simp [e])

/-! ### Eight-cliques -/

/-- Colour everything outside `Q ≠ ∅` so that all pairs in `J` get different colours, where `J` is
a set of new edges.  Each vertex may receive at most two new edges, and at most as many as it has
neighbours in `Q`; at most six vertices receive any. -/
theorem add_edges (hG : ChildMinimal G) {Q T : Finset V} {J : V → V → Prop} (hne : Q.Nonempty)
    (hT : T.card ≤ 6) (hsym : ∀ a b, J a b → J b a) (hirr : ∀ a, ¬ J a a)
    (hJT : ∀ a b, J a b → a ∈ T)
    (hJ : ∀ u, ∃ X Y : Finset V, (∀ b, J u b → b ∈ X) ∧ X.card ≤ 2 ∧ X.card ≤ Y.card ∧ Y ⊆ Q ∧
      ∀ y ∈ Y, G.Adj u y) :
    ∃ g, Good G g (univ \ Q) ∧ ∀ a b, a ∉ Q → b ∉ Q → J a b → g a ≠ g b := by
  classical
  let G₁ : SimpleGraph V :=
    { Adj := fun a b => G.Adj a b ∨ J a b
      symm := ⟨fun a b h => h.imp (fun h => h.symm) (hsym a b)⟩
      loopless := ⟨fun a h => h.elim (G.loopless.irrefl a) (hirr a)⟩ }
  have hcol : ColOn G₁ (univ \ Q) 8 := by
    refine hG.colOn_of_le G₁ (fun a b h => Or.inl h) ?_ ?_ ?_
    · intro h
      obtain ⟨q, hq⟩ := hne
      have : q ∈ univ \ Q := by rw [h]; exact mem_univ q
      exact (mem_sdiff.mp this).2 hq
    · intro v _
      obtain ⟨X, Y, hX, -, hXY, hYQ, hY⟩ := hJ v
      have a1 := deg_compl hG Q v
      have a2 := le_degIn_of_subset hYQ hY
      have a3 : degIn G₁ (univ \ Q) v ≤ degIn G (univ \ Q) v + X.card := by
        refine (card_le_card (t := anchors G (univ \ Q) v ∪ X) ?_).trans (card_union_le _ _)
        intro u hu
        obtain ⟨h1, h2⟩ := mem_anchors.mp hu
        rcases h2 with h2 | h2
        · exact mem_union_left _ (mem_anchors.mpr ⟨h1, h2⟩)
        · exact mem_union_right _ (hX u h2)
      omega
    · intro K _ hcl
      refine no_nine hG (U := K) (T := T) hcl.card_eq hT ?_ ?_
      · intro a ha b hb hab nab
        rcases hcl.isClique ha hb hab with h | h
        · exact absurd h nab
        · exact hJT a b h
      · intro u hu
        obtain ⟨X, Y, hX, hX2, -⟩ := hJ u
        have h3 : K.erase u ⊆ anchors G K u ∪ X := by
          intro v hv
          obtain ⟨h4, h5⟩ := mem_erase.mp hv
          rcases hcl.isClique hu h5 h4.symm with h | h
          · exact mem_union_left _ (mem_anchors.mpr ⟨h5, h⟩)
          · exact mem_union_right _ (hX v h)
        have h4 := (card_le_card h3).trans (card_union_le _ _)
        rw [card_erase_of_mem hu, hcl.card_eq] at h4
        unfold degIn
        omega
  obtain ⟨g, h1, h2⟩ := hcol
  refine ⟨g, ⟨h1, fun u hu v hv huv => h2 u hu v hv (Or.inl huv)⟩, fun a b ha hb hab => ?_⟩
  exact h2 a (by simp [ha]) b (by simp [hb]) (Or.inr hab)

theorem outer_le_two (hG : ChildMinimal G) {Q : Finset V} (hQ8 : Q.card = 8) (hQ : CliqueOn G Q) {q : V}
    (hq : q ∈ Q) : (anchors G (univ \ Q) q).card ≤ 2 := by
  have h1 := deg_compl hG Q q
  have h2 := clique_degIn hQ hq
  unfold degIn at h1 h2
  omega

/-- Let `z ∉ Q` have at least two neighbours in the 8-clique `Q`, and let `v ∈ Q` be a
non-neighbour of `z`.  If `G - Q` is coloured so that `z` differs from the outside neighbours of
`v`, then all neighbours of `z` in `Q` see one further colour outside `Q`. -/
theorem finish_eight (hG : ChildMinimal G) {Q : Finset V} (hQ8 : Q.card = 8) (hQ : CliqueOn G Q) {z v : V}
    (hz : z ∉ Q) (h2 : 2 ≤ degIn G Q z) (hv : v ∈ Q) (hvz : ¬ G.Adj z v) {g : V → ℕ}
    (hg : Good G g (univ \ Q)) (hgv : ∀ a, a ∉ Q → G.Adj v a → g a ≠ g z) :
    ∃ d, d ≠ g z ∧ ∀ c ∈ Q, G.Adj z c → ∃ t, t ∉ Q ∧ t ≠ z ∧ G.Adj c t ∧ g t = d := by
  classical
  obtain ⟨C, hC⟩ : ∃ C, C = anchors G Q z := ⟨_, rfl⟩
  have hCQ : C ⊆ Q := by rw [hC]; exact filter_subset _ _
  have hC2 : 2 ≤ C.card := by rw [hC]; exact h2
  have mC : ∀ c, c ∈ C ↔ c ∈ Q ∧ G.Adj z c := fun c => by rw [hC]; exact mem_anchors
  have vC : v ∉ C := fun h => hvz ((mC v).mp h).2
  have vR : v ∉ univ \ Q := by simp [hv]
  have g1 := extend_one hg vR (hg.1 z (by simp [hz])) (a := g z) (by
    intro h
    obtain ⟨u, hu, hvu, he⟩ := mem_seen.mp h
    exact hgv u (mem_sdiff.mp hu).2 hvu he)
  have hsub : insert v (univ \ Q) ∪ (Q \ C).erase v = univ \ C := by
    ext u
    simp only [mem_union, mem_insert, mem_sdiff, mem_univ, true_and, mem_erase]
    by_cases e : u = v
    · subst e; simp [vC]
    · by_cases h : u ∈ Q
      · simp [e, h]
      · have : u ∉ C := fun h' => h (hCQ h')
        simp [e, h, this]
  obtain ⟨g', he, hg'⟩ := extend_greedy g1 (D := (Q \ C).erase v) (by
      rw [Finset.disjoint_left]
      intro u hu hu'
      obtain ⟨a1, a2⟩ := mem_erase.mp hu
      rcases mem_insert.mp hu' with h | h
      · exact a1 h
      · exact (mem_sdiff.mp h).2 (mem_sdiff.mp a2).1) (by
    intro u hu
    rw [hsub]
    obtain ⟨a1, a2⟩ := mem_sdiff.mp (mem_erase.mp hu).2
    have a3 := le_degIn_of_subset (G := G) (Subset.refl C) (v := u) fun c hc =>
      hQ u a1 c (hCQ hc) fun e => a2 (e ▸ hc)
    have a4 := deg_compl hG C u
    omega)
  rw [hsub] at hg'
  have out : ∀ t, t ∉ Q → g' t = g t := by
    intro t ht
    rw [he t (mem_insert_of_mem (by simp [ht])), Function.update_of_ne (fun e : t = v => ht (e ▸ hv))]
  have gv : g' v = g z := by rw [he v (mem_insert_self _ _), Function.update_self]
  have gz : g z ∈ (Q \ C).image g' := mem_image.mpr ⟨v, mem_sdiff.mpr ⟨hv, vC⟩, gv⟩
  obtain ⟨d, hd, h⟩ := obstr hG (C := C) (S := insert z (Q \ C)) hg' ((Q \ C).image g') (by
      have h1 := card_image_le (s := Q \ C) (f := g')
      have h3 := card_sdiff_add_card_eq_card hCQ
      omega) (by
      intro s hs
      rcases mem_insert.mp hs with rfl | hs
      · rw [out _ hz]; exact gz
      · exact mem_image_of_mem g' hs) (by
      intro c hc
      have h1 := outer_le_two hG hQ8 hQ (hCQ hc)
      have h3 : anchors G (univ \ C) c \ insert z (Q \ C) ⊆ (anchors G (univ \ Q) c).erase z := by
        intro u hu
        simp only [mem_sdiff, mem_anchors, mem_univ, true_and, mem_insert, not_or, mem_erase] at hu ⊢
        tauto
      have h4 : z ∈ anchors G (univ \ Q) c :=
        mem_anchors.mpr ⟨by simp [hz], ((mC c).mp hc).2.symm⟩
      have h5 := card_le_card h3
      rw [card_erase_of_mem h4] at h5
      omega)
  refine ⟨d, fun e => hd (e ▸ gz), fun c hc hzc => ?_⟩
  obtain ⟨t, t1, t2, t3, t4⟩ := h c ((mC c).mpr ⟨hc, hzc⟩)
  simp only [mem_insert, mem_sdiff, not_or, not_and, not_not] at t2
  have tQ : t ∉ Q := fun h => t1 (t2.2 h)
  exact ⟨t, tQ, t2.1, t3, (out t tQ).symm.trans t4⟩

/-- If `z ∉ Q` has at least two neighbours in an 8-clique `Q`, some other vertex outside `Q` is
adjacent to all of them. -/
theorem common_outer (hG : ChildMinimal G) {Q : Finset V} (hQ8 : Q.card = 8) (hQ : CliqueOn G Q) {z : V}
    (hz : z ∉ Q) (h2 : 2 ≤ degIn G Q z) :
    ∃ x, x ∉ Q ∧ x ≠ z ∧ ∀ c ∈ Q, G.Adj z c → G.Adj x c := by
  classical
  obtain ⟨v, hv, hvz⟩ : ∃ v ∈ Q, ¬ G.Adj z v := by
    by_contra h
    push Not at h
    have h1 : ∀ c ∈ Q, G.Adj c z := fun c hc => (h c hc).symm
    exact no_K9 hG (by rw [card_insert_of_notMem hz, hQ8]) (clique_insert hQ h1)
  have hN2 := outer_le_two hG hQ8 hQ hv
  obtain ⟨N, hN⟩ : ∃ N, N = anchors G (univ \ Q) v := ⟨_, rfl⟩
  rw [← hN] at hN2
  have mN : ∀ a, a ∈ N ↔ a ∉ Q ∧ G.Adj v a := fun a => by rw [hN, mem_anchors]; simp
  have zN : z ∉ N := fun h => hvz ((mN z).mp h).2.symm
  obtain ⟨c₀, hc₀, hzc₀⟩ : ∃ c ∈ Q, G.Adj z c := degIn_pos_iff.mp (by omega)
  -- first colouring: `z` differs from the outside neighbours of `v`
  obtain ⟨g, hg, hgJ⟩ := add_edges hG (Q := Q) (T := insert z N)
    (J := fun a b => a = z ∧ b ∈ N ∨ b = z ∧ a ∈ N) ⟨v, hv⟩
    ((card_insert_le _ _).trans (by omega)) (fun a b h => Or.symm h)
    (fun a h => by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact zN h)
    (fun a b h => by
      rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem h)
    (by
      intro u
      by_cases e : u = z
      · refine ⟨N, anchors G Q z, ?_, hN2, hN2.trans h2, filter_subset _ _, ?_⟩
        · rintro b (⟨-, h⟩ | ⟨-, h⟩)
          · exact h
          · exact absurd (e ▸ h) zN
        · intro y hy; rw [e]; exact (mem_anchors.mp hy).2
      · by_cases h : u ∈ N
        · refine ⟨{z}, {v}, ?_, by simp, by simp, singleton_subset_iff.mpr hv, ?_⟩
          · rintro b (⟨h', -⟩ | ⟨h', -⟩)
            · exact absurd h' e
            · exact mem_singleton.mpr h'
          · intro y hy; rw [mem_singleton.mp hy]; exact ((mN u).mp h).2.symm
        · refine ⟨∅, ∅, ?_, by simp, by simp, empty_subset _, by simp⟩
          rintro b (⟨h', -⟩ | ⟨-, h'⟩)
          · exact absurd h' e
          · exact absurd h' h)
  obtain ⟨d, -, hd⟩ := finish_eight hG hQ8 hQ hz h2 hv hvz hg fun a ha hva =>
    hgJ a z ha hz (Or.inr ⟨rfl, (mN a).mpr ⟨ha, hva⟩⟩)
  obtain ⟨x, xQ, xz, hcx, -⟩ := hd c₀ hc₀ hzc₀
  refine ⟨x, xQ, xz, ?_⟩
  by_contra hno
  push Not at hno
  obtain ⟨c₁, hc₁, hzc₁, hxc₁⟩ := hno
  obtain ⟨a, aQ, az, hca, -⟩ := hd c₁ hc₁ hzc₁
  have xa : x ≠ a := fun e => hxc₁ (e ▸ hca.symm)
  have uniq : ∀ c ∈ Q, G.Adj z c → ∀ t t', t ∉ Q → t' ∉ Q → t ≠ z → t' ≠ z → G.Adj c t →
      G.Adj c t' → t = t' := by
    intro c hc hzc t t' h1 h3 h4 h5 h6 h7
    by_contra h8
    have h9 : ({z, t, t'} : Finset V) ⊆ anchors G (univ \ Q) c := by
      intro u hu
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact mem_anchors.mpr ⟨by simp [hz], hzc.symm⟩
      · exact mem_anchors.mpr ⟨by simp [h1], h6⟩
      · exact mem_anchors.mpr ⟨by simp [h3], h7⟩
    have h10 := card_le_card h9
    rw [card_insert_of_notMem (by simp [h4.symm, h5.symm]), card_pair h8] at h10
    have := outer_le_two hG hQ8 hQ hc
    omega
  -- second colouring: moreover `x` and `a` differ
  have side : ∀ p q c, p ∉ Q → p ≠ z → c ∈ Q → G.Adj z c → G.Adj c p →
      ∃ X Y : Finset V, (∀ b, (b = z ∧ p ∈ N ∨ b = q) → b ∈ X) ∧ X.card ≤ 2 ∧
        X.card ≤ Y.card ∧ Y ⊆ Q ∧ ∀ y ∈ Y, G.Adj p y := by
    intro p q c pQ pz hc hzc hcp
    by_cases h : p ∈ N
    · have hcv : c ≠ v := fun e => hvz (e ▸ hzc)
      refine ⟨{z, q}, {c, v}, ?_, card_le_two, ?_, insert_subset hc (singleton_subset_iff.mpr hv), ?_⟩
      · rintro b (⟨h, -⟩ | h) <;> simp [h]
      · rw [card_pair hcv]; exact card_le_two
      · intro y hy
        simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact hcp.symm
        · exact ((mN p).mp h).2.symm
    · refine ⟨{q}, {c}, ?_, by simp, by simp, singleton_subset_iff.mpr hc, ?_⟩
      · rintro b (⟨-, h'⟩ | h')
        · exact absurd h' h
        · simp [h']
      · intro y hy; rw [mem_singleton.mp hy]; exact hcp.symm
  obtain ⟨g', hg', hgJ'⟩ := add_edges hG (Q := Q) (T := insert z (insert x (insert a N)))
    (J := fun p q => (p = z ∧ q ∈ N ∨ q = z ∧ p ∈ N) ∨ (p = x ∧ q = a ∨ p = a ∧ q = x)) ⟨v, hv⟩
    (by
      have h1 := card_insert_le z (insert x (insert a N))
      have h3 := card_insert_le x (insert a N)
      have h4 := card_insert_le a N
      omega)
    (fun p q h => by tauto)
    (fun p h => by
      rcases h with (⟨rfl, h⟩ | ⟨rfl, h⟩) | (⟨h, h'⟩ | ⟨h, h'⟩)
      · exact zN h
      · exact zN h
      · exact xa (h.symm.trans h')
      · exact xa (h'.symm.trans h))
    (fun p q h => by
      simp only [mem_insert]
      tauto)
    (by
      intro u
      by_cases e : u = z
      · refine ⟨N, anchors G Q z, ?_, hN2, hN2.trans h2, filter_subset _ _, ?_⟩
        · rintro b ((⟨-, h⟩ | ⟨-, h⟩) | (⟨h, -⟩ | ⟨h, -⟩))
          · exact h
          · exact absurd (e ▸ h) zN
          · exact absurd (h.symm.trans e) xz
          · exact absurd (h.symm.trans e) az
        · intro y hy; rw [e]; exact (mem_anchors.mp hy).2
      · by_cases ex : u = x
        · obtain ⟨X, Y, hX, hr⟩ := side x a c₀ xQ xz hc₀ hzc₀ hcx
          subst ex
          refine ⟨X, Y, fun b hb => hX b ?_, hr⟩
          tauto
        · by_cases ea : u = a
          · obtain ⟨X, Y, hX, hr⟩ := side a x c₁ aQ az hc₁ hzc₁ hca
            subst ea
            refine ⟨X, Y, fun b hb => hX b ?_, hr⟩
            tauto
          · by_cases h : u ∈ N
            · refine ⟨{z}, {v}, ?_, by simp, by simp, singleton_subset_iff.mpr hv, ?_⟩
              · intro b hb
                rw [mem_singleton]
                tauto
              · intro y hy; rw [mem_singleton.mp hy]; exact ((mN u).mp h).2.symm
            · refine ⟨∅, ∅, ?_, by simp, by simp, empty_subset _, by simp⟩
              intro b hb
              exfalso
              tauto)
  obtain ⟨d', -, hd'⟩ := finish_eight hG hQ8 hQ hz h2 hv hvz hg' fun p hp hvp =>
    hgJ' p z hp hz (Or.inl (Or.inr ⟨rfl, (mN p).mpr ⟨hp, hvp⟩⟩))
  obtain ⟨t, a1, a2, a3, a4⟩ := hd' c₀ hc₀ hzc₀
  obtain ⟨t', b1, b2, b3, b4⟩ := hd' c₁ hc₁ hzc₁
  rw [uniq c₀ hc₀ hzc₀ t x a1 xQ a2 xz a3 hcx] at a4
  rw [uniq c₁ hc₁ hzc₁ t' a b1 aQ b2 az b3 hca] at b4
  exact hgJ' x a xQ aQ (Or.inr (Or.inl ⟨rfl, rfl⟩)) (a4.trans b4.symm)

/-- **Cranston–Rabern, Corollary 2.11** at `Δ = 9`: a vertex outside an 8-clique of a mule has at
most one neighbour in it. -/
theorem eight_clique (hG : ChildMinimal G) {Q : Finset V} (hQ8 : Q.card = 8) (hQ : CliqueOn G Q) {z : V}
    (hz : z ∉ Q) : degIn G Q z ≤ 1 := by
  classical
  by_contra hlt
  have h2 : 2 ≤ degIn G Q z := by omega
  obtain ⟨x, xQ, xz, hx⟩ := common_outer hG hQ8 hQ hz h2
  have hsub : anchors G Q z ⊆ anchors G Q x := fun c hc =>
    mem_anchors.mpr ⟨(mem_anchors.mp hc).1, hx c (mem_anchors.mp hc).1 (mem_anchors.mp hc).2⟩
  have h2x : 2 ≤ degIn G Q x := h2.trans (card_le_card hsub)
  obtain ⟨c₀, hc₀, hzc₀⟩ : ∃ c ∈ Q, G.Adj z c := degIn_pos_iff.mp (by omega)
  have only : ∀ c ∈ Q, G.Adj z c → ∀ t, t ∉ Q → G.Adj c t → t = z ∨ t = x := by
    intro c hc hzc t ht hct
    by_contra h
    push Not at h
    have h9 : ({t, z, x} : Finset V) ⊆ anchors G (univ \ Q) c := by
      intro u hu
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact mem_anchors.mpr ⟨by simp [ht], hct⟩
      · exact mem_anchors.mpr ⟨by simp [hz], hzc.symm⟩
      · exact mem_anchors.mpr ⟨by simp [xQ], (hx c hc hzc).symm⟩
    have h10 := card_le_card h9
    rw [card_insert_of_notMem (by simp [h.1, h.2]), card_pair xz.symm] at h10
    have := outer_le_two hG hQ8 hQ hc
    omega
  -- `z` and `x` have the same neighbours in `Q`
  have hxz : ∀ c ∈ Q, G.Adj x c → G.Adj z c := by
    obtain ⟨x', xQ', xx', hx'⟩ := common_outer hG hQ8 hQ xQ h2x
    have : x' = z := (only c₀ hc₀ hzc₀ x' xQ' (hx' c₀ hc₀ (hx c₀ hc₀ hzc₀)).symm).resolve_right xx'
    rw [this] at hx'
    exact hx'
  obtain ⟨C, hC⟩ : ∃ C, C = anchors G Q z := ⟨_, rfl⟩
  have hCQ : C ⊆ Q := by rw [hC]; exact filter_subset _ _
  have hC2 : 2 ≤ C.card := by rw [hC]; exact h2
  have mC : ∀ c, c ∈ C ↔ c ∈ Q ∧ G.Adj z c := fun c => by rw [hC]; exact mem_anchors
  have h3 := card_sdiff_add_card_eq_card hCQ
  have hV : 1 < (Q \ C).card := by
    by_contra h4
    have hCcl := clique_mono hQ hCQ
    have hCz : ∀ c ∈ C, G.Adj c z := fun c hc => ((mC c).mp hc).2.symm
    rcases (Q \ C).eq_empty_or_nonempty with h5 | ⟨v, hv⟩
    · rw [h5, card_empty] at h3
      exact no_K9 hG (by rw [card_insert_of_notMem (notMem_of_adj hCz)]; omega)
        (clique_insert hCcl hCz)
    · have := card_pos.mpr ⟨v, hv⟩
      obtain ⟨h6, h7⟩ := mem_sdiff.mp hv
      exact no_K9_minus_edge hG (C := C) (x := z) (y := v) (by omega) hCcl
        (fun e => hz (e ▸ h6)) hCz fun c hc => hQ c (hCQ hc) v h6 fun e => h7 (e ▸ hc)
  obtain ⟨v₁, hv₁, v₂, hv₂, hv₁₂⟩ := one_lt_card.mp hV
  obtain ⟨q₁, n₁⟩ := mem_sdiff.mp hv₁
  obtain ⟨q₂, n₂⟩ := mem_sdiff.mp hv₂
  have zv₁ : ¬ G.Adj z v₁ := fun h => n₁ ((mC _).mpr ⟨q₁, h⟩)
  have zv₂ : ¬ G.Adj z v₂ := fun h => n₂ ((mC _).mpr ⟨q₂, h⟩)
  have xv₁ : ¬ G.Adj x v₁ := fun h => zv₁ (hxz _ q₁ h)
  have xv₂ : ¬ G.Adj x v₂ := fun h => zv₂ (hxz _ q₂ h)
  obtain ⟨N₁, hN₁⟩ : ∃ N, N = anchors G (univ \ Q) v₁ := ⟨_, rfl⟩
  obtain ⟨N₂, hN₂⟩ : ∃ N, N = anchors G (univ \ Q) v₂ := ⟨_, rfl⟩
  have c₁ := outer_le_two hG hQ8 hQ q₁
  have c₂ := outer_le_two hG hQ8 hQ q₂
  rw [← hN₁] at c₁
  rw [← hN₂] at c₂
  have mN₁ : ∀ a, a ∈ N₁ ↔ a ∉ Q ∧ G.Adj v₁ a := fun a => by rw [hN₁, mem_anchors]; simp
  have mN₂ : ∀ a, a ∈ N₂ ↔ a ∉ Q ∧ G.Adj v₂ a := fun a => by rw [hN₂, mem_anchors]; simp
  have z₁ : z ∉ N₁ := fun h => zv₁ ((mN₁ z).mp h).2.symm
  have z₂ : z ∉ N₂ := fun h => zv₂ ((mN₂ z).mp h).2.symm
  have x₁ : x ∉ N₁ := fun h => xv₁ ((mN₁ x).mp h).2.symm
  have x₂ : x ∉ N₂ := fun h => xv₂ ((mN₂ x).mp h).2.symm
  obtain ⟨g, hg, hgJ⟩ := add_edges hG (Q := Q) (T := insert z (insert x (N₁ ∪ N₂)))
    (J := fun p q => (p = z ∧ q ∈ N₁ ∨ q = z ∧ p ∈ N₁) ∨ (p = x ∧ q ∈ N₂ ∨ q = x ∧ p ∈ N₂))
    ⟨c₀, hc₀⟩
    (by
      have h1 := card_insert_le z (insert x (N₁ ∪ N₂))
      have h3 := card_insert_le x (N₁ ∪ N₂)
      have h4 := card_union_le N₁ N₂
      omega)
    (fun p q h => by tauto)
    (fun p h => by
      rcases h with (⟨rfl, h⟩ | ⟨rfl, h⟩) | (⟨rfl, h⟩ | ⟨rfl, h⟩)
      · exact z₁ h
      · exact z₁ h
      · exact x₂ h
      · exact x₂ h)
    (fun p q h => by
      simp only [mem_insert, mem_union]
      tauto)
    (by
      intro u
      by_cases e : u = z
      · refine ⟨N₁, anchors G Q z, ?_, c₁, c₁.trans h2, filter_subset _ _, ?_⟩
        · rintro b ((⟨-, h⟩ | ⟨-, h⟩) | (⟨h, -⟩ | ⟨-, h⟩))
          · exact h
          · exact absurd (e ▸ h) z₁
          · exact absurd (h.symm.trans e) xz
          · exact absurd (e ▸ h) z₂
        · intro y hy; rw [e]; exact (mem_anchors.mp hy).2
      · by_cases ex : u = x
        · refine ⟨N₂, anchors G Q x, ?_, c₂, c₂.trans h2x, filter_subset _ _, ?_⟩
          · rintro b ((⟨h, -⟩ | ⟨-, h⟩) | (⟨-, h⟩ | ⟨-, h⟩))
            · exact absurd h e
            · exact absurd (ex ▸ h) x₁
            · exact h
            · exact absurd (ex ▸ h) x₂
          · intro y hy; rw [ex]; exact (mem_anchors.mp hy).2
        · by_cases m₁ : u ∈ N₁ <;> by_cases m₂ : u ∈ N₂
          · refine ⟨{z, x}, {v₁, v₂}, ?_, card_le_two, by rw [card_pair hv₁₂]; exact card_le_two,
              insert_subset q₁ (singleton_subset_iff.mpr q₂), ?_⟩
            · intro b hb; simp only [mem_insert, mem_singleton]; tauto
            · intro y hy
              simp only [mem_insert, mem_singleton] at hy
              rcases hy with rfl | rfl
              · exact ((mN₁ u).mp m₁).2.symm
              · exact ((mN₂ u).mp m₂).2.symm
          · refine ⟨{z}, {v₁}, ?_, by simp, by simp, singleton_subset_iff.mpr q₁, ?_⟩
            · intro b hb; rw [mem_singleton]; tauto
            · intro y hy; rw [mem_singleton.mp hy]; exact ((mN₁ u).mp m₁).2.symm
          · refine ⟨{x}, {v₂}, ?_, by simp, by simp, singleton_subset_iff.mpr q₂, ?_⟩
            · intro b hb; rw [mem_singleton]; tauto
            · intro y hy; rw [mem_singleton.mp hy]; exact ((mN₂ u).mp m₂).2.symm
          · refine ⟨∅, ∅, ?_, by simp, by simp, empty_subset _, by simp⟩
            intro b hb
            exfalso
            tauto)
  have g₁ : ∀ a, a ∉ Q → G.Adj v₁ a → g a ≠ g z := fun a ha h =>
    hgJ a z ha hz (Or.inl (Or.inr ⟨rfl, (mN₁ a).mpr ⟨ha, h⟩⟩))
  have g₂ : ∀ a, a ∉ Q → G.Adj v₂ a → g a ≠ g x := fun a ha h =>
    hgJ a x ha xQ (Or.inr (Or.inr ⟨rfl, (mN₂ a).mpr ⟨ha, h⟩⟩))
  by_cases hzx : g z = g x
  · obtain ⟨d, hd, h⟩ := finish_eight hG hQ8 hQ hz h2 q₁ zv₁ hg g₁
    obtain ⟨t, t1, t2, t3, t4⟩ := h c₀ hc₀ hzc₀
    rw [(only c₀ hc₀ hzc₀ t t1 t3).resolve_left t2] at t4
    exact hd (t4.symm.trans hzx.symm)
  · -- give `v₁` the colour of `z` and `v₂` the colour of `x`
    have hR₁ : v₁ ∉ univ \ Q := by simp [q₁]
    have hR₂ : v₂ ∉ insert v₁ (univ \ Q) := by simp [q₂, hv₁₂.symm]
    have good₁ := extend_one hg hR₁ (hg.1 z (by simp [hz])) (a := g z) (by
      intro h
      obtain ⟨u, hu, hvu, he⟩ := mem_seen.mp h
      exact g₁ u (mem_sdiff.mp hu).2 hvu he)
    have up : ∀ u, u ∉ Q → Function.update g v₁ (g z) u = g u := fun u hu =>
      Function.update_of_ne (fun e => hu (by rw [e]; exact q₁)) _ _
    have good₂ := extend_one good₁ hR₂ (hg.1 x (by simp [xQ])) (a := g x) (by
      intro h
      obtain ⟨u, hu, hvu, he⟩ := mem_seen.mp h
      rcases mem_insert.mp hu with rfl | hu
      · rw [Function.update_self] at he; exact hzx he
      · have hu := (mem_sdiff.mp hu).2
        rw [up u hu] at he
        exact g₂ u hu hvu he)
    have hsub : insert v₂ (insert v₁ (univ \ Q)) ∪ ((Q \ C).erase v₁).erase v₂ = univ \ C := by
      ext u
      simp only [mem_union, mem_insert, mem_sdiff, mem_univ, true_and, mem_erase]
      by_cases e₁ : u = v₁
      · subst e₁; simp [n₁]
      · by_cases e₂ : u = v₂
        · subst e₂; simp [n₂]
        · by_cases h : u ∈ Q
          · simp [e₁, e₂, h]
          · have : u ∉ C := fun h' => h (hCQ h')
            simp [h, this]
    obtain ⟨g', he, hg'⟩ := extend_greedy good₂ (D := ((Q \ C).erase v₁).erase v₂) (by
        rw [Finset.disjoint_left]
        intro u hu hu'
        simp only [mem_insert, mem_sdiff, mem_univ, true_and, mem_erase] at hu hu'
        tauto) (by
      intro u hu
      rw [hsub]
      obtain ⟨a1, a2⟩ := mem_sdiff.mp (mem_erase.mp (mem_erase.mp hu).2).2
      have a3 := le_degIn_of_subset (G := G) (Subset.refl C) (v := u) fun c hc =>
        hQ u a1 c (hCQ hc) fun e => a2 (e ▸ hc)
      have a4 := deg_compl hG C u
      omega)
    rw [hsub] at hg'
    have out : ∀ t, t ∉ Q → g' t = g t := by
      intro t ht
      rw [he t (mem_insert_of_mem (mem_insert_of_mem (by simp [ht]))),
        Function.update_of_ne (fun e : t = v₂ => ht (by rw [e]; exact q₂)), up t ht]
    have gv₁ : g' v₁ = g z := by
      rw [he v₁ (mem_insert_of_mem (mem_insert_self _ _)), Function.update_of_ne hv₁₂,
        Function.update_self]
    have gv₂ : g' v₂ = g x := by rw [he v₂ (mem_insert_self _ _), Function.update_self]
    have empt : ∀ c ∈ C, anchors G (univ \ C) c \ insert z (insert x (Q \ C)) = ∅ := by
      intro c hc
      rw [eq_empty_iff_forall_notMem]
      intro t ht
      simp only [mem_sdiff, mem_anchors, mem_univ, true_and, mem_insert, not_or] at ht
      obtain ⟨⟨t1, t2⟩, t3, t4, t5⟩ := ht
      have tQ : t ∉ Q := fun h => t5 ⟨h, t1⟩
      rcases only c (hCQ hc) ((mC c).mp hc).2 t tQ t2 with h | h
      · exact t3 h
      · exact t4 h
    obtain ⟨d, -, h⟩ := obstr hG (C := C) (S := insert z (insert x (Q \ C))) hg'
      ((Q \ C).image g') (by
        have h1 := card_image_le (s := Q \ C) (f := g')
        omega) (by
        intro s hs
        rcases mem_insert.mp hs with rfl | hs
        · rw [out _ hz, ← gv₁]; exact mem_image_of_mem g' hv₁
        · rcases mem_insert.mp hs with rfl | hs
          · rw [out _ xQ, ← gv₂]; exact mem_image_of_mem g' hv₂
          · exact mem_image_of_mem g' hs)
      (fun c hc => by rw [empt c hc]; simp)
    have hcC : c₀ ∈ C := (mC c₀).mpr ⟨hc₀, hzc₀⟩
    obtain ⟨t, t1, t2, t3, -⟩ := h c₀ hcC
    have : t ∈ anchors G (univ \ C) c₀ \ insert z (insert x (Q \ C)) :=
      mem_sdiff.mpr ⟨mem_anchors.mpr ⟨by simp [t1], t3⟩, t2⟩
    rw [empt c₀ hcC] at this
    exact notMem_empty t this

/-! ### Triangles with six common neighbours -/

/-- Two nonadjacent vertices outside `R` with at most nine neighbours in `R` altogether can be
given one colour together with a colouring of `R`. -/
theorem merge_pair (hG : ChildMinimal G) {R : Finset V} {u v : V} (hu : u ∉ R) (hv : v ∉ R) (huv : u ≠ v)
    (nuv : ¬ G.Adj u v) (hn : (nb G R {u, v}).card ≤ 9) :
    ∃ g, Good G g (R ∪ {u, v}) ∧ g u = g v := by
  have hR : (R ∪ {u, v}) \ ({u, v} ∪ ∅) ⊆ R := by
    intro w hw
    simp only [union_empty, mem_sdiff, mem_union] at hw
    tauto
  have hnb := nb_mono (G := G) (S := {u, v}) hR
  obtain ⟨g, hg, hgS, -⟩ := merge hG G (fun _ _ h => h) (R := R ∪ {u, v}) (S := {u, v}) (T := ∅)
    subset_union_right (empty_subset _) (disjoint_empty_right _) (indep_pair nuv) indep_empty
    (Or.inr (by rw [card_pair huv])) (fun v _ _ _ => (degIn_le_degree _ v).trans (hG.degree_le v))
    (by rw [card_empty]; exact (card_le_card hnb).trans hn)
    (by rw [nb_empty, card_empty, card_pair huv]; omega) (fun K _ h h' => no_K9 hG h h')
    (by
      intro K hK h8 hcl
      have hKR : ∀ w ∈ K, w ∈ R ∧ ∃ s ∈ ({u, v} : Finset V), G.Adj s w := fun w hw =>
        mem_nb.mp (hnb (hK hw))
      have h1 := eight_clique hG h8 hcl (z := u) fun h => hu (hKR u h).1
      have h2 := eight_clique hG h8 hcl (z := v) fun h => hv (hKR v h).1
      have h3 : K ⊆ anchors G K u ∪ anchors G K v := by
        intro w hw
        obtain ⟨-, s, hs, hsw⟩ := hKR w hw
        simp only [mem_insert, mem_singleton] at hs
        rcases hs with rfl | rfl
        · exact mem_union_left _ (mem_anchors.mpr ⟨hw, hsw⟩)
        · exact mem_union_right _ (mem_anchors.mpr ⟨hw, hsw⟩)
      have h4 := (card_le_card h3).trans (card_union_le _ _)
      unfold degIn at h1 h2
      omega)
    (by intro K hK h _; rw [nb_empty, subset_empty] at hK; rw [hK, card_empty] at h; omega)
    (by intro K _ hK h _; rw [nb_empty, subset_empty] at hK; rw [hK, card_empty] at h; omega)
  exact ⟨g, hg, hgS u (by simp) v (by simp)⟩

omit [Fintype V] in
/-- Give two nonadjacent new vertices a colour neither of them sees. -/
theorem colour_pair {g : V → ℕ} {R : Finset V} (hg : Good G g R) {u v : V} (hu : u ∉ R)
    (hv : v ∉ R) (huv : u ≠ v) (nuv : ¬ G.Adj u v) {a : ℕ} (ha : a < 8) (hau : a ∉ seen G g R u)
    (hav : a ∉ seen G g R v) :
    ∃ g', (∀ w ∈ R, g' w = g w) ∧ Good G g' (R ∪ {u, v}) ∧ g' u = a ∧ g' v = a := by
  have h1 := extend_one hg hu ha hau
  have hv' : v ∉ insert u R := by simp [huv.symm, hv]
  have up : ∀ w ∈ R, Function.update g u a w = g w := fun w hw =>
    Function.update_of_ne (fun e => hu (by rw [← e]; exact hw)) _ _
  have h2 := extend_one h1 hv' ha (by
    intro h
    obtain ⟨w, hw, hvw, he⟩ := mem_seen.mp h
    rcases mem_insert.mp hw with rfl | hw
    · exact nuv hvw.symm
    · rw [up w hw] at he
      exact hav (mem_seen.mpr ⟨w, hw, hvw, he⟩))
  refine ⟨Function.update (Function.update g u a) v a, ?_, ?_, ?_, Function.update_self _ _ _⟩
  · intro w hw
    rw [Function.update_of_ne (fun e => hv (by rw [← e]; exact hw)), up w hw]
  · have : R ∪ {u, v} = insert v (insert u R) := by
      ext w; simp only [mem_union, mem_insert, mem_singleton]; tauto
    rw [this]; exact h2
  · rw [Function.update_of_ne huv, Function.update_self]

omit [Fintype V] [DecidableRel G.Adj] in
/-- If each vertex of `D` is adjacent to exactly one end of every nonadjacent pair, and there is
such a pair, then `G[D]` is a disjoint union of two cliques. -/
theorem split_two {D : Finset V}
    (hx : ∀ w ∈ D, ∀ w' ∈ D, w ≠ w' → ¬ G.Adj w w' → ∀ t ∈ D, t ≠ w → t ≠ w' →
      (G.Adj t w ↔ ¬ G.Adj t w'))
    {p q : V} (hp : p ∈ D) (hq : q ∈ D) (hpq : p ≠ q) (npq : ¬ G.Adj p q) :
    ∃ X Y : Finset V, X ∪ Y = D ∧ Disjoint X Y ∧ CliqueOn G X ∧ CliqueOn G Y ∧
      (∀ x ∈ X, ∀ y ∈ Y, ¬ G.Adj x y) ∧ X.Nonempty ∧ Y.Nonempty ∧ Y.card ≤ X.card := by
  classical
  let X := D.filter fun t => t = p ∨ G.Adj t p
  let Y := D.filter fun t => t = q ∨ G.Adj t q
  have mX : ∀ t, t ∈ X ↔ t ∈ D ∧ (t = p ∨ G.Adj t p) := fun t => mem_filter
  have mY : ∀ t, t ∈ Y ↔ t ∈ D ∧ (t = q ∨ G.Adj t q) := fun t => mem_filter
  have nqp : ¬ G.Adj q p := fun h => npq h.symm
  -- nonadjacency to one of `p`, `q` is adjacency to the other
  have hXq : ∀ t ∈ X, t ≠ q ∧ ¬ G.Adj t q := by
    intro t ht
    obtain ⟨h1, h2⟩ := (mX t).mp ht
    rcases h2 with rfl | h2
    · exact ⟨hpq, npq⟩
    · have h3 : t ≠ q := fun e => nqp (e ▸ h2)
      exact ⟨h3, (hx p hp q hq hpq npq t h1 h2.ne h3).mp h2⟩
  have hYp : ∀ t ∈ Y, t ≠ p ∧ ¬ G.Adj t p := by
    intro t ht
    obtain ⟨h1, h2⟩ := (mY t).mp ht
    rcases h2 with rfl | h2
    · exact ⟨hpq.symm, nqp⟩
    · have h3 : t ≠ p := fun e => npq (e ▸ h2)
      exact ⟨h3, (hx q hq p hp hpq.symm nqp t h1 h2.ne h3).mp h2⟩
  have hU : X ∪ Y = D := by
    ext t
    rw [mem_union, mX, mY]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro h
      by_cases e1 : t = p
      · exact Or.inl ⟨h, Or.inl e1⟩
      · by_cases e2 : t = q
        · exact Or.inr ⟨h, Or.inl e2⟩
        · have := hx p hp q hq hpq npq t h e1 e2
          tauto
  have hdis : Disjoint X Y := by
    rw [Finset.disjoint_left]
    intro t h1 h2
    have h3 := hXq t h1
    rcases ((mY t).mp h2).2 with h | h
    · exact h3.1 h
    · exact h3.2 h
  -- transitivity of adjacency inside `D`
  have tr : ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, a ≠ b → G.Adj c a → G.Adj c b → G.Adj a b := by
    intro a ha b hb c hc hab h1 h2
    by_contra h
    exact (hx a ha b hb hab h c hc h1.ne h2.ne).mp h1 h2
  have cX : CliqueOn G X := by
    intro a ha b hb hab
    obtain ⟨a1, a2⟩ := (mX a).mp ha
    obtain ⟨b1, b2⟩ := (mX b).mp hb
    rcases a2 with rfl | a2
    · rcases b2 with rfl | b2
      · exact absurd rfl hab
      · exact b2.symm
    · rcases b2 with rfl | b2
      · exact a2
      · exact tr a a1 b b1 p hp hab a2.symm b2.symm
  have cY : CliqueOn G Y := by
    intro a ha b hb hab
    obtain ⟨a1, a2⟩ := (mY a).mp ha
    obtain ⟨b1, b2⟩ := (mY b).mp hb
    rcases a2 with rfl | a2
    · rcases b2 with rfl | b2
      · exact absurd rfl hab
      · exact b2.symm
    · rcases b2 with rfl | b2
      · exact a2
      · exact tr a a1 b b1 q hq hab a2.symm b2.symm
  have nXY : ∀ x ∈ X, ∀ y ∈ Y, ¬ G.Adj x y := by
    intro x h1 y h2 h
    obtain ⟨a1, a2⟩ := (mX x).mp h1
    obtain ⟨b1, b2⟩ := (mY y).mp h2
    have h3 := hXq x h1
    rcases b2 with rfl | b2
    · exact h3.2 h
    · exact h3.2 (tr x a1 q hq y b1 h3.1 h.symm b2)
  have pX : p ∈ X := (mX p).mpr ⟨hp, Or.inl rfl⟩
  have qY : q ∈ Y := (mY q).mpr ⟨hq, Or.inl rfl⟩
  rcases le_total Y.card X.card with h | h
  · exact ⟨X, Y, hU, hdis, cX, cY, nXY, ⟨p, pX⟩, ⟨q, qY⟩, h⟩
  · exact ⟨Y, X, by rw [union_comm, hU], hdis.symm, cY, cX, fun x h1 y h2 h => nXY y h2 x h1 h.symm,
      ⟨q, qY⟩, ⟨p, pX⟩, h⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem join_notMem {C B : Finset V} (hj : ∀ c ∈ C, ∀ b ∈ B, G.Adj c b) {b : V} (hb : b ∈ B) :
    b ∉ C := fun h => G.loopless.irrefl b (hj b h b hb)

/-- Degrees in the join of a triangle `C` and `B`. -/
theorem join_deg (hG : ChildMinimal G) {C B : Finset V} (hC : C.card = 3)
    (hj : ∀ c ∈ C, ∀ b ∈ B, G.Adj c b) {b : V} (hb : b ∈ B) :
    degIn G (univ \ (C ∪ B)) b + degIn G B b ≤ 6 := by
  have h1 := deg_compl hG (C ∪ B) b
  have h2 : Disjoint C B := Finset.disjoint_left.mpr fun c hc hcB => join_notMem hj hcB hc
  rw [degIn_union h2] at h1
  have h3 := le_degIn_of_subset (G := G) (Subset.refl C) (v := b) fun c hc => (hj c hc b hb).symm
  omega

/-- A triangle joined to `B` with `|B| ≥ 6`: `B` has no 5-clique. -/
theorem join_no_K5 (hG : ChildMinimal G) {C B : Finset V} (hC : C.card = 3) (hcl : CliqueOn G C)
    (hB : 6 ≤ B.card) (hj : ∀ c ∈ C, ∀ b ∈ B, G.Adj c b) {K : Finset V} (hK : K ⊆ B)
    (h5 : K.card = 5) (hKc : CliqueOn G K) : False := by
  have hd : Disjoint C K := Finset.disjoint_left.mpr fun c hc hcK => join_notMem hj (hK hcK) hc
  have hQ : CliqueOn G (C ∪ K) := by
    intro a ha b hb hab
    rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
    · exact hcl a ha b hb hab
    · exact hj a ha b (hK hb)
    · exact (hj b hb a (hK ha)).symm
    · exact hKc a ha b hb hab
  obtain ⟨b, hb, hbK⟩ : ∃ b ∈ B, b ∉ K := exists_mem_notMem_of_card_lt_card (by omega)
  have h1 := eight_clique hG (by rw [card_union_of_disjoint hd]; omega) hQ (z := b) (by
    intro h
    exact (mem_union.mp h).elim (join_notMem hj hb) hbK)
  have h2 := le_degIn_of_subset (G := G) (subset_union_left (s₁ := C) (s₂ := K)) (v := b)
    fun c hc => (hj c hc b hb).symm
  omega

/-- Finishing a triangle `C` joined to `B`: if the part `D ⊆ B` is coloured with few enough
colours, then `C` sees one further colour outside `C ∪ B`. -/
theorem join_finish (hG : ChildMinimal G) {C B D : Finset V} (hC : C.card = 3) (hcl : CliqueOn G C)
    (hB : 6 ≤ B.card) (hj : ∀ c ∈ C, ∀ b ∈ B, G.Adj c b) (hD : D ⊆ B) {g : V → ℕ}
    (hg : Good G g (univ \ (C ∪ B) ∪ D)) (hn : (D.image g).card + (B \ D).card ≤ 5) :
    ∃ d, ∀ c ∈ C, ∃ t, t ∉ C ∧ t ∉ B ∧ G.Adj c t ∧ g t = d := by
  have hsub : univ \ (C ∪ B) ∪ D ∪ B \ D = univ \ C := by
    ext v
    simp only [mem_union, mem_sdiff, mem_univ, true_and, not_or]
    constructor
    · rintro ((h | h) | h)
      · exact h.1
      · exact join_notMem hj (hD h)
      · exact join_notMem hj h.1
    · intro h; tauto
  obtain ⟨g', he, hg'⟩ := extend_greedy hg (D := B \ D) (by
      rw [Finset.disjoint_left]
      intro v hv hv'
      simp only [mem_union, mem_sdiff, mem_univ, true_and, not_or] at hv hv'
      tauto) (by
    intro v hv
    rw [hsub]
    have h1 := deg_compl hG C v
    have h2 := le_degIn_of_subset (G := G) (Subset.refl C) (v := v)
      fun c hc => (hj c hc v (mem_sdiff.mp hv).1).symm
    omega)
  rw [hsub] at hg'
  have hP : (B.image g').card ≤ 5 := by
    have h1 : B.image g' = D.image g ∪ (B \ D).image g' := by
      have h2 : D.image g = D.image g' := image_congr fun v hv =>
        (he v (mem_union_right _ hv)).symm
      rw [h2, ← image_union, union_sdiff_of_subset hD]
    rw [h1]
    exact (card_union_le _ _).trans ((Nat.add_le_add_left card_image_le _).trans hn)
  obtain ⟨d, -, h⟩ := obstr hG (C := C) (S := B) hg' (B.image g') (by omega)
    (fun s hs => mem_image_of_mem g' hs) (by
      intro c hc
      have h1 := deg_compl hG C c
      have h2 := clique_degIn hcl hc
      have h3 : B ⊆ anchors G (univ \ C) c := fun b hb =>
        mem_anchors.mpr ⟨by simp [join_notMem hj hb], hj c hc b hb⟩
      rw [card_sdiff_of_subset h3]
      unfold degIn at h1 h2
      omega)
  refine ⟨d, fun c hc => ?_⟩
  obtain ⟨t, t1, t2, t3, t4⟩ := h c hc
  exact ⟨t, t1, t2, t3, (he t (mem_union_left _ (by simp [t1, t2]))).symm.trans t4⟩

/-- Triangle joined to `K₄ + K₃`. -/
theorem no_K3_join_K4_K3 (hG : ChildMinimal G) {C X Y : Finset V} (hC : C.card = 3) (hcl : CliqueOn G C)
    (hX : X.card = 4) (hY : Y.card = 3) (cX : CliqueOn G X) (cY : CliqueOn G Y)
    (hXY : Disjoint X Y) (nXY : ∀ x ∈ X, ∀ y ∈ Y, ¬ G.Adj x y)
    (hj : ∀ c ∈ C, ∀ b ∈ X ∪ Y, G.Adj c b) : False := by
  classical
  have hB : (X ∪ Y).card = 7 := by rw [card_union_of_disjoint hXY]; omega
  obtain ⟨R, hR⟩ : ∃ R, R = univ \ (C ∪ (X ∪ Y)) := ⟨_, rfl⟩
  have dX : ∀ x ∈ X, (anchors G R x).card ≤ 3 := by
    intro x hx
    have h1 := join_deg hG hC hj (mem_union_left Y hx)
    have h2 := clique_degIn cX hx
    have h3 := degIn_mono (G := G) (subset_union_left (s₁ := X) (s₂ := Y)) x
    rw [← hR] at h1
    unfold degIn at *
    omega
  have dY : ∀ y ∈ Y, (anchors G R y).card ≤ 4 := by
    intro y hy
    have h1 := join_deg hG hC hj (mem_union_right X hy)
    have h2 := clique_degIn cY hy
    have h3 := degIn_mono (G := G) (subset_union_right (s₁ := X) (s₂ := Y)) y
    rw [← hR] at h1
    unfold degIn at *
    omega
  have nbp : ∀ x y, nb G R {x, y} = anchors G R x ∪ anchors G R y := by
    intro x y; ext v; simp [mem_nb, mem_anchors, and_or_left]
  have XR : ∀ v ∈ X ∪ Y, v ∉ R := fun v hv h => by
    rw [hR] at h
    exact (mem_sdiff.mp h).2 (mem_union_right _ hv)
  obtain ⟨c₀, hc₀⟩ : C.Nonempty := card_pos.mp (by omega)
  -- a colouring with two repeated pairs is impossible, so there is a 7-clique
  have main : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, x₁ ≠ x₂ → y₁ ≠ y₂ →
      ∃ A, A.card = 7 ∧ CliqueOn G A ∧ A = anchors G R x₁ ∪ anchors G R y₁ ∧
        A = anchors G R x₂ ∪ anchors G R y₂ := by
    intro x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂ hx hy
    by_contra hno
    have e₁₁ : x₁ ≠ y₁ := fun e => Finset.disjoint_left.mp hXY hx₁ (e ▸ hy₁)
    have e₁₂ : x₁ ≠ y₂ := fun e => Finset.disjoint_left.mp hXY hx₁ (e ▸ hy₂)
    have e₂₁ : x₂ ≠ y₁ := fun e => Finset.disjoint_left.mp hXY hx₂ (e ▸ hy₁)
    have e₂₂ : x₂ ≠ y₂ := fun e => Finset.disjoint_left.mp hXY hx₂ (e ▸ hy₂)
    have hDR : (R ∪ ({x₁, y₁} ∪ {x₂, y₂})) \ ({x₁, y₁} ∪ {x₂, y₂}) ⊆ R := by
      intro v hv
      obtain ⟨h1, h2⟩ := mem_sdiff.mp hv
      exact (mem_union.mp h1).resolve_right h2
    have b1 := nb_mono (G := G) (S := {x₁, y₁}) hDR
    have b2 := nb_mono (G := G) (S := {x₂, y₂}) hDR
    rw [nbp] at b1 b2
    have u1 := card_union_le (anchors G R x₁) (anchors G R y₁)
    have u2 := card_union_le (anchors G R x₂) (anchors G R y₂)
    have k1 := card_le_card b1
    have k2 := card_le_card b2
    have d1 := dX x₁ hx₁
    have d2 := dX x₂ hx₂
    have d3 := dY y₁ hy₁
    have d4 := dY y₂ hy₂
    have p1 := card_pair e₁₁
    have p2 := card_pair e₂₂
    obtain ⟨g, hg, g1, g2⟩ := merge hG G (fun _ _ h => h) (R := R ∪ ({x₁, y₁} ∪ {x₂, y₂})) (S := {x₁, y₁})
      (T := {x₂, y₂}) (subset_union_left.trans subset_union_right)
      (subset_union_right.trans subset_union_right)
      (by simp [hx.symm, e₁₂.symm, e₂₁, hy.symm])
      (indep_pair (nXY _ hx₁ _ hy₁)) (indep_pair (nXY _ hx₂ _ hy₂)) (Or.inr (by omega))
      (fun v _ _ _ => (degIn_le_degree _ v).trans (hG.degree_le v)) (by omega) (by omega)
      (fun K _ h h' => no_K9 hG h h')
      (fun K hK h _ => by have := card_le_card hK; omega)
      (fun K hK h _ => by have := card_le_card hK; omega)
      (fun K h1 h2 h3 h4 => hno ⟨K, h3, h4, eq_of_subset_of_card_le (h1.trans b1) (by omega),
        eq_of_subset_of_card_le (h2.trans b2) (by omega)⟩)
    have hDB : ({x₁, y₁} ∪ {x₂, y₂} : Finset V) ⊆ X ∪ Y := by
      intro v hv
      simp only [mem_union, mem_insert, mem_singleton] at hv ⊢
      rcases hv with (rfl | rfl) | (rfl | rfl) <;> tauto
    have hD4 : ({x₁, y₁} ∪ {x₂, y₂} : Finset V).card = 4 := by
      rw [card_union_of_disjoint (by simp [hx.symm, e₁₂.symm, e₂₁, hy.symm])]; omega
    have him : (({x₁, y₁} ∪ {x₂, y₂} : Finset V).image g).card ≤ 2 := by
      refine (card_le_card (t := {g x₁, g x₂}) ?_).trans card_le_two
      intro a ha
      obtain ⟨v, hv, rfl⟩ := mem_image.mp ha
      simp only [mem_union, mem_insert, mem_singleton] at hv ⊢
      rcases hv with (rfl | rfl) | (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inl (g1 _ (by simp) _ (by simp))
      · exact Or.inr rfl
      · exact Or.inr (g2 _ (by simp) _ (by simp))
    rw [hR] at hg
    obtain ⟨d, hd⟩ := join_finish hG hC hcl (by omega) hj hDB hg (by
      rw [card_sdiff_of_subset hDB]; omega)
    obtain ⟨t, t1, t2, t3, -⟩ := hd c₀ hc₀
    -- but `c₀` has no neighbour outside `C ∪ X ∪ Y`
    have h1 := deg_compl hG C c₀
    have h2 := clique_degIn hcl hc₀
    have h3 : insert t (X ∪ Y) ⊆ anchors G (univ \ C) c₀ := by
      refine insert_subset (mem_anchors.mpr ⟨by simp [t1], t3⟩) fun b hb => ?_
      exact mem_anchors.mpr ⟨by simp [join_notMem hj hb], hj c₀ hc₀ b hb⟩
    have h4 := card_le_card h3
    rw [card_insert_of_notMem t2] at h4
    unfold degIn at h1 h2
    omega
  obtain ⟨x₁, hx₁, x₂, hx₂, hx⟩ := one_lt_card.mp (show 1 < X.card by omega)
  obtain ⟨y₁, hy₁, y₂, hy₂, hy⟩ := one_lt_card.mp (show 1 < Y.card by omega)
  have disj : ∀ x ∈ X, ∀ y ∈ Y, ∀ q, q ∈ anchors G R x → q ∉ anchors G R y := by
    intro x hx y hy q h1 h2
    obtain ⟨x', hx', hxx⟩ := exists_mem_ne (show 1 < X.card by omega) x
    obtain ⟨y', hy', hyy⟩ := exists_mem_ne (show 1 < Y.card by omega) y
    obtain ⟨A, hA, -, hA1, -⟩ := main x hx x' hx' y hy y' hy' hxx.symm hyy.symm
    have h3 := card_union_add_card_inter (anchors G R x) (anchors G R y)
    rw [← hA1] at h3
    have h4 := card_pos.mpr ⟨q, mem_inter.mpr ⟨h1, h2⟩⟩
    have h5 := dX x hx
    have h6 := dY y hy
    omega
  obtain ⟨A, hA, hAc, hA1, -⟩ := main x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂ hx hy
  obtain ⟨q, hq⟩ : (anchors G R x₁).Nonempty := by
    refine card_pos.mp ?_
    have h1 := card_union_le (anchors G R x₁) (anchors G R y₁)
    rw [← hA1] at h1
    have := dY y₁ hy₁
    omega
  have hqX : ∀ x ∈ X, G.Adj q x := by
    intro x hxX
    by_cases e : x = x₁
    · rw [e]; exact (mem_anchors.mp hq).2.symm
    · obtain ⟨A', -, -, h1, h2⟩ := main x₁ hx₁ x hxX y₁ hy₁ y₂ hy₂ (Ne.symm e) hy
      have h3 : q ∈ A' := by rw [h1]; exact mem_union_left _ hq
      rw [h2] at h3
      exact (mem_anchors.mp ((mem_union.mp h3).resolve_right (disj x₁ hx₁ y₂ hy₂ q hq))).2.symm
  have hqA : q ∈ A := by rw [hA1]; exact mem_union_left _ hq
  have hAR : A ⊆ R := by
    rw [hA1]; exact union_subset (filter_subset _ _) (filter_subset _ _)
  have hdA : Disjoint (A.erase q) X := Finset.disjoint_left.mpr fun v h1 h2 =>
    XR v (mem_union_left _ h2) (hAR (mem_erase.mp h1).2)
  have h1 := le_degIn_of_subset (G := G) (v := q) (subset_univ (A.erase q ∪ X)) (by
    intro v hv
    rcases mem_union.mp hv with hv | hv
    · exact hAc q hqA v (mem_erase.mp hv).2 (mem_erase.mp hv).1.symm
    · exact hqX v hv)
  rw [card_union_of_disjoint hdA, card_erase_of_mem hqA, degIn_univ] at h1
  have := hG.degree_le q
  omega

omit [Fintype V] in
theorem degIn_erase {B : Finset V} {u : V} (hu : u ∈ B) (w : V) :
    degIn G (B.erase u) w + (if G.Adj w u then 1 else 0) = degIn G B w := by
  have h := degIn_union (G := G) (J := B.erase u) (K := {u}) (by simp) w
  rw [union_comm, ← insert_eq, insert_erase hu] at h
  rw [h]
  congr 1
  unfold degIn anchors
  rw [filter_singleton]
  split_ifs <;> simp

omit [Fintype V] [DecidableEq V] in
/-- The colours left for a vertex. -/
theorem card_left {g : V → ℕ} {R : Finset V} (v : V) :
    8 ≤ (range 8 \ seen G g R v).card + degIn G R v := by
  have h1 := le_card_sdiff (seen G g R v) (range 8)
  have h2 := card_seen_le (G := G) g R v
  rw [card_range] at h1
  omega

/-- A triangle joined to seven vertices is impossible. -/
theorem no_K3_join_seven (hG : ChildMinimal G) {C B : Finset V} (hC : C.card = 3) (hcl : CliqueOn G C)
    (hB : B.card = 7) (hj : ∀ c ∈ C, ∀ b ∈ B, G.Adj c b) : False := by
  classical
  obtain ⟨R, hR⟩ : ∃ R, R = univ \ (C ∪ B) := ⟨_, rfl⟩
  have BR : ∀ v ∈ B, v ∉ R := fun v hv h => by
    rw [hR] at h
    exact (mem_sdiff.mp h).2 (mem_union_right _ hv)
  obtain ⟨c₀, hc₀⟩ : C.Nonempty := card_pos.mp (by omega)
  have dR : ∀ b ∈ B, degIn G R b + degIn G B b ≤ 6 := fun b hb => by
    rw [hR]; exact join_deg hG hC hj hb
  have K5 : ∀ K ⊆ B, K.card = 5 → ¬ CliqueOn G K := fun K hK h5 hKc =>
    join_no_K5 hG hC hcl (by omega) hj hK h5 hKc
  -- no colouring of `R` and of a part of `B` saves two colours on `B`
  have fin : ∀ D ⊆ B, ∀ g, Good G g (R ∪ D) → (D.image g).card + (B \ D).card ≤ 5 → False := by
    intro D hD g hg hn
    rw [hR] at hg
    obtain ⟨d, hd⟩ := join_finish hG hC hcl (by omega) hj hD hg hn
    obtain ⟨t, t1, t2, t3, -⟩ := hd c₀ hc₀
    have h1 := deg_compl hG C c₀
    have h2 := clique_degIn hcl hc₀
    have h3 : insert t B ⊆ anchors G (univ \ C) c₀ := by
      refine insert_subset (mem_anchors.mpr ⟨by simp [t1], t3⟩) fun b hb => ?_
      exact mem_anchors.mpr ⟨by simp [join_notMem hj hb], hj c₀ hc₀ b hb⟩
    have h4 := card_le_card h3
    rw [card_insert_of_notMem t2] at h4
    unfold degIn at h1 h2
    omega
  -- what one repeated pair `u`, `v` forces on the other five vertices
  have B1 : ∀ u ∈ B, ∀ v ∈ B, u ≠ v → ¬ G.Adj u v →
      (∃ g, Good G g (R ∪ {u, v}) ∧ g u = g v) →
      ∀ w ∈ (B.erase u).erase v, ∀ w' ∈ (B.erase u).erase v, w ≠ w' → ¬ G.Adj w w' →
        ¬ (G.Adj w u ∧ G.Adj w v) ∧ ∀ t ∈ (B.erase u).erase v, t ≠ w → t ≠ w' →
          (G.Adj t w ↔ ¬ G.Adj t w') := by
    rintro u hu v hv huv nuv ⟨g, hg, hgv⟩
    obtain ⟨D, hD⟩ : ∃ D, D = (B.erase u).erase v := ⟨_, rfl⟩
    rw [← hD]
    have mD : ∀ w, w ∈ D ↔ w ∈ B ∧ w ≠ u ∧ w ≠ v := fun w => by
      rw [hD, mem_erase, mem_erase]; tauto
    have hvu : v ∈ B.erase u := mem_erase.mpr ⟨huv.symm, hv⟩
    have D5 : D.card = 5 := by
      rw [hD, card_erase_of_mem hvu, card_erase_of_mem hu, hB]
    have hgR : Good G g R := hg.mono subset_union_left
    have hgu8 : g u < 8 := hg.1 u (by simp)
    have wR : ∀ w ∈ D, w ∉ R ∪ {u, v} := by
      intro w hw h
      obtain ⟨h1, h2, h3⟩ := (mD w).mp hw
      rcases mem_union.mp h with h | h
      · exact BR w h1 h
      · simp only [mem_insert, mem_singleton] at h
        tauto
    have uvB : ({u, v} : Finset V) ⊆ B := insert_subset hu (singleton_subset_iff.mpr hv)
    -- a third vertex cannot take the colour of `u`
    have third : ∀ w ∈ D, ¬ G.Adj w u → ¬ G.Adj w v → g u ∈ seen G g R w := by
      intro w hw h1 h2
      by_contra h3
      have hw' := (mD w).mp hw
      have h4 := extend_one hg (wR w hw) hgu8 (by
        intro h
        obtain ⟨t, ht, hwt, he⟩ := mem_seen.mp h
        rcases mem_union.mp ht with ht | ht
        · exact h3 (mem_seen.mpr ⟨t, ht, hwt, he⟩)
        · simp only [mem_insert, mem_singleton] at ht
          rcases ht with rfl | rfl
          · exact h1 hwt
          · exact h2 hwt)
      have h5 : insert w (R ∪ {u, v}) = R ∪ {w, u, v} := by
        ext t; simp only [mem_insert, mem_union, mem_singleton]; tauto
      rw [h5] at h4
      have h6 : ({w, u, v} : Finset V).card = 3 := by
        rw [card_insert_of_notMem (by simp [hw'.2.1, hw'.2.2]), card_pair huv]
      have h7 : ({w, u, v} : Finset V) ⊆ B := insert_subset hw'.1 uvB
      refine fin {w, u, v} h7 _ h4 ?_
      have h8 : (({w, u, v} : Finset V).image (Function.update g w (g u))).card ≤ 1 := by
        refine (card_le_card (t := {g u}) ?_).trans (card_singleton _).le
        intro a ha
        obtain ⟨t, ht, rfl⟩ := mem_image.mp ha
        simp only [mem_insert, mem_singleton] at ht ⊢
        rcases ht with rfl | rfl | rfl
        · exact Function.update_self _ _ _
        · exact Function.update_of_ne hw'.2.1.symm _ _
        · rw [Function.update_of_ne hw'.2.2.symm]; exact hgv.symm
      rw [card_sdiff_of_subset h7]
      omega
    let L : V → Finset ℕ := fun w => (range 8 \ seen G g R w).erase (g u)
    have Lc : ∀ w ∈ D, degIn G D w + 2 + (if G.Adj w u ∧ G.Adj w v then 1 else 0) ≤
        (L w).card := by
      intro w hw
      have hw' := (mD w).mp hw
      have a1 := card_left (G := G) (g := g) (R := R) w
      have a2 := dR w hw'.1
      have a3 := degIn_erase (G := G) hu w
      have a4 := degIn_erase (G := G) hvu w
      rw [← hD] at a4
      have a5 := pred_card_le_card_erase (s := range 8 \ seen G g R w) (a := g u)
      have a6 : (L w).card = ((range 8 \ seen G g R w).erase (g u)).card := rfl
      by_cases h1 : G.Adj w u <;> by_cases h2 : G.Adj w v <;>
        simp only [h1, h2, ite_true, ite_false, and_self, and_false, and_true] at a3 a4 ⊢
      · omega
      · omega
      · omega
      · have h3 := third w hw h1 h2
        have h4 : (range 8 \ seen G g R w).erase (g u) = range 8 \ seen G g R w :=
          erase_eq_of_notMem fun h => (mem_sdiff.mp h).2 h3
        rw [h4] at a6
        omega
    have Ldis : ∀ w ∈ D, ∀ w' ∈ D, w ≠ w' → ¬ G.Adj w w' → Disjoint (L w) (L w') := by
      intro w hw w' hw' hww nww
      rw [Finset.disjoint_left]
      intro a ha ha'
      have k := (mD w).mp hw
      have k' := (mD w').mp hw'
      obtain ⟨b1, b2⟩ := mem_erase.mp ha
      obtain ⟨b3, b4⟩ := mem_sdiff.mp b2
      obtain ⟨-, b5⟩ := mem_erase.mp ha'
      obtain ⟨-, b6⟩ := mem_sdiff.mp b5
      have up : ∀ x, a ∉ seen G g R x → a ∉ seen G g (R ∪ {u, v}) x := by
        intro x hx h
        obtain ⟨t, ht, hxt, he⟩ := mem_seen.mp h
        rcases mem_union.mp ht with ht | ht
        · exact hx (mem_seen.mpr ⟨t, ht, hxt, he⟩)
        · simp only [mem_insert, mem_singleton] at ht
          rcases ht with rfl | rfl
          · exact b1 he.symm
          · exact b1 (he.symm.trans hgv.symm)
      obtain ⟨g', c1, c2, c3, c4⟩ := colour_pair hg (wR w hw) (wR w' hw') hww nww
        (mem_range.mp b3) (up w b4) (up w' b6)
      rw [union_assoc] at c2
      have h1 : Disjoint ({u, v} : Finset V) {w, w'} := by
        simp [k.2.1, k.2.2, k'.2.1, k'.2.2]
      have h2 : ({u, v} ∪ {w, w'} : Finset V) ⊆ B :=
        union_subset uvB (insert_subset k.1 (singleton_subset_iff.mpr k'.1))
      refine fin _ h2 g' c2 ?_
      have h3 : (({u, v} ∪ {w, w'} : Finset V).image g').card ≤ 2 := by
        refine (card_le_card (t := {g u, a}) ?_).trans card_le_two
        intro x hx
        obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
        simp only [mem_union, mem_insert, mem_singleton] at ht ⊢
        rcases ht with (rfl | rfl) | (rfl | rfl)
        · exact Or.inl (c1 _ (by simp))
        · exact Or.inl ((c1 _ (by simp)).trans hgv.symm)
        · exact Or.inr c3
        · exact Or.inr c4
      rw [card_sdiff_of_subset h2, card_union_of_disjoint h1, card_pair huv, card_pair hww]
      omega
    intro w hw w' hw' hww nww
    have P7 : ((range 8).erase (g u)).card = 7 := by
      rw [card_erase_of_mem (mem_range.mpr hgu8), card_range]
    obtain ⟨e1, e2, e3⟩ := two_cliques (G := G) (D := D) (L := L) (P := (range 8).erase (g u))
      (by omega) (fun x _ => erase_subset_erase _ sdiff_subset)
      (fun x hx => by have := Lc x hx; omega) Ldis hw hw' hww nww
    refine ⟨fun h => ?_, e3⟩
    have e4 := Lc w hw
    have e5 := Lc w' hw'
    simp only [h, and_self, ite_true] at e4
    omega
  -- a first repeated pair
  obtain ⟨u, hu, v, hv, huv, nuv, huvg⟩ : ∃ u ∈ B, ∃ v ∈ B, u ≠ v ∧ ¬ G.Adj u v ∧
      ∃ g, Good G g (R ∪ {u, v}) ∧ g u = g v := by
    by_contra hno
    obtain ⟨g, g1, g2⟩ := hG.colOn (R := R) (by
      intro h
      have : c₀ ∈ R := by rw [h]; exact mem_univ _
      rw [hR] at this
      exact (mem_sdiff.mp this).2 (mem_union_left _ hc₀))
    have hncl : ¬ CliqueOn G B := by
      intro h
      obtain ⟨K, hK, hK5⟩ := exists_subset_card_eq (show 5 ≤ B.card by omega)
      exact K5 K hK hK5 (clique_mono h hK)
    unfold CliqueOn at hncl
    push Not at hncl
    obtain ⟨u, hu, v, hv, huv, nuv⟩ := hncl
    have hL : ∀ b ∈ B, degIn G B b + 2 ≤ (range 8 \ seen G g R b).card := by
      intro b hb
      have h1 := card_left (G := G) (g := g) (R := R) b
      have h2 := dR b hb
      omega
    obtain ⟨e1, e2, -⟩ := two_cliques (G := G) (D := B) (L := fun b => range 8 \ seen G g R b)
      (P := range 8) (by rw [card_range]; omega) (fun _ _ => sdiff_subset) hL (by
        intro x hx y hy hxy nxy
        rw [Finset.disjoint_left]
        intro a ha ha'
        obtain ⟨g', -, h2, h3, h4⟩ := colour_pair (G := G) ⟨g1, g2⟩ (BR x hx) (BR y hy) hxy nxy
          (mem_range.mp (mem_sdiff.mp ha).1) (mem_sdiff.mp ha).2 (mem_sdiff.mp ha').2
        exact hno ⟨x, hx, y, hy, hxy, nxy, g', h2, h3.trans h4.symm⟩) hu hv huv nuv
    have h1 := hL u hu
    have h2 := hL v hv
    rw [card_range] at e2
    omega
  obtain ⟨D, hD⟩ : ∃ D, D = (B.erase u).erase v := ⟨_, rfl⟩
  have mD : ∀ w, w ∈ D ↔ w ∈ B ∧ w ≠ u ∧ w ≠ v := fun w => by
    rw [hD, mem_erase, mem_erase]; tauto
  have D5 : D.card = 5 := by
    rw [hD, card_erase_of_mem (mem_erase.mpr ⟨huv.symm, hv⟩), card_erase_of_mem hu, hB]
  have DB : D ⊆ B := fun w hw => ((mD w).mp hw).1
  have hDx := B1 u hu v hv huv nuv huvg
  rw [← hD] at hDx
  obtain ⟨p, hp, q, hq, hpq, npq⟩ : ∃ p ∈ D, ∃ q ∈ D, p ≠ q ∧ ¬ G.Adj p q := by
    by_contra h
    push Not at h
    exact K5 D DB D5 fun a ha b hb hab => h a ha b hb hab
  obtain ⟨X, Y, hXY, dXY, cX, cY, nXY, -, hYne, hle⟩ :=
    split_two (fun w hw w' hw' h1 h2 => (hDx w hw w' hw' h1 h2).2) hp hq hpq npq
  have hcard := card_union_of_disjoint dXY
  rw [hXY, D5] at hcard
  have XD : X ⊆ D := by rw [← hXY]; exact subset_union_left
  have YD : Y ⊆ D := by rw [← hXY]; exact subset_union_right
  have XYne : ∀ x ∈ X, ∀ y ∈ Y, x ≠ y := fun x hx y hy e =>
    Finset.disjoint_left.mp dXY hx (e ▸ hy)
  -- every pair across `X`, `Y` can also be repeated
  have cross : ∀ x ∈ X, ∀ y ∈ Y, ∀ w ∈ B, ∀ w' ∈ B, w ≠ x → w ≠ y → w' ≠ x → w' ≠ y →
      w ≠ w' → ¬ G.Adj w w' → ∀ t ∈ B, t ≠ x → t ≠ y → t ≠ w → t ≠ w' →
        (G.Adj t w ↔ ¬ G.Adj t w') := by
    intro x hx y hy w hw w' hw' a1 a2 a3 a4 hww nww t ht a5 a6
    have hxB := DB (XD hx)
    have hyB := DB (YD hy)
    have hxy := XYne x hx y hy
    have nxy := nXY x hx y hy
    have d1 := clique_degIn cX hx
    have d2 := clique_degIn cY hy
    have d3 := degIn_mono (G := G) (XD.trans DB) x
    have d4 := degIn_mono (G := G) (YD.trans DB) y
    have d5 := dR x hxB
    have d6 := dR y hyB
    have hnb := nb_pair_le (G := G) (X := R) (x := x) (y := y)
    have hg := merge_pair hG (BR x hxB) (BR y hyB) hxy nxy (by omega)
    exact (B1 x hxB y hyB hxy nxy hg w (by simp [a1, a2, hw]) w' (by simp [a3, a4, hw']) hww
      nww).2 t (by simp [a5, a6, ht])
  -- it suffices that one vertex of `X` is adjacent to one of `u`, `v`
  have last : ∀ u v, u ∈ B → v ∈ B → u ≠ v → ¬ G.Adj u v → (∀ w ∈ D, w ≠ u ∧ w ≠ v) →
      (∀ w ∈ B, w = u ∨ w = v ∨ w ∈ D) → ∀ x₀ ∈ X, G.Adj x₀ u → False := by
    intro u v hu hv huv nuv hne hcov x₀ hx₀ hxu
    have third : ∀ x ∈ X, ∀ x' ∈ X, ∃ x'' ∈ X, x'' ≠ x ∧ x'' ≠ x' := by
      intro x hx x' hx'
      obtain ⟨z, hz⟩ : ((X.erase x).erase x').Nonempty := by
        refine card_pos.mp ?_
        have h1 := pred_card_le_card_erase (s := X.erase x) (a := x')
        have h2 := pred_card_le_card_erase (s := X) (a := x)
        omega
      obtain ⟨h1, h2⟩ := mem_erase.mp hz
      obtain ⟨h3, h4⟩ := mem_erase.mp h2
      exact ⟨z, h4, h3, h1⟩
    obtain ⟨y₀, hy₀⟩ := hYne
    have neX : ∀ x ∈ X, x ≠ u ∧ x ≠ v := fun x hx => hne x (XD hx)
    have neY : ∀ y ∈ Y, y ≠ u ∧ y ≠ v := fun y hy => hne y (YD hy)
    have XB : ∀ x ∈ X, x ∈ B := fun x hx => DB (XD hx)
    have YB : ∀ y ∈ Y, y ∈ B := fun y hy => DB (YD hy)
    have Xu : ∀ x ∈ X, G.Adj x u := by
      intro x hx
      by_cases e : x = x₀
      · rw [e]; exact hxu
      by_contra h
      obtain ⟨x', hx', h1, h2⟩ := third x hx x₀ hx₀
      exact (cross x' hx' y₀ hy₀ x (XB x hx) u hu h1.symm (XYne x hx y₀ hy₀) (neX x' hx').1.symm
        (neY y₀ hy₀).1.symm (neX x hx).1 h x₀ (XB x₀ hx₀) h2.symm (XYne x₀ hx₀ y₀ hy₀)
        (Ne.symm e) (neX x₀ hx₀).1).mp (cX x₀ hx₀ x hx (Ne.symm e)) hxu
    have Xv : ∀ x ∈ X, ¬ G.Adj x v := by
      intro x hx
      obtain ⟨x', hx', h1, -⟩ := third x hx x hx
      exact (cross x' hx' y₀ hy₀ u hu v hv (neX x' hx').1.symm (neY y₀ hy₀).1.symm
        (neX x' hx').2.symm (neY y₀ hy₀).2.symm huv nuv x (XB x hx) h1.symm
        (XYne x hx y₀ hy₀) (neX x hx).1 (neX x hx).2).mp (Xu x hx)
    have uX : u ∉ X := fun h => (neX u h).1 rfl
    have vY : v ∉ Y := fun h => (neY v h).2 rfl
    have cX' : CliqueOn G (insert u X) := clique_insert cX Xu
    have hX4 : X.card ≤ 3 := by
      by_contra h
      obtain ⟨K, hK, hK5⟩ := exists_subset_card_eq
        (show 5 ≤ (insert u X).card by rw [card_insert_of_notMem uX]; omega)
      exact K5 K (hK.trans (insert_subset hu (XD.trans DB))) hK5 (clique_mono cX' hK)
    have Yv : ∀ y ∈ Y, G.Adj y v ∧ ¬ G.Adj y u := by
      intro y hy
      obtain ⟨y', hy', hyy⟩ := exists_mem_ne (show 1 < Y.card by omega) y
      obtain ⟨x, hx, hxx, -⟩ := third x₀ hx₀ x₀ hx₀
      have h1 := cross x hx y' hy' v hv x₀ (XB x₀ hx₀) (neX x hx).2.symm (neY y' hy').2.symm
        hxx.symm (XYne x₀ hx₀ y' hy') (neX x₀ hx₀).2.symm (fun h => Xv x₀ hx₀ h.symm)
        y (YB y hy) (XYne x hx y hy).symm hyy.symm (neY y hy).2 (XYne x₀ hx₀ y hy).symm
      have h2 := cross x hx y' hy' v hv u hu (neX x hx).2.symm (neY y' hy').2.symm
        (neX x hx).1.symm (neY y' hy').1.symm huv.symm (fun h => nuv h.symm)
        y (YB y hy) (XYne x hx y hy).symm hyy.symm (neY y hy).2 (neY y hy).1
      have h3 := h1.mpr fun h => nXY x₀ hx₀ y hy h.symm
      exact ⟨h3, h2.mp h3⟩
    have cY' : CliqueOn G (insert v Y) := clique_insert cY fun y hy => (Yv y hy).1
    refine no_K3_join_K4_K3 hG (X := insert u X) (Y := insert v Y) hC hcl
      (by rw [card_insert_of_notMem uX]; omega) (by rw [card_insert_of_notMem vY]; omega) cX' cY'
      ?_ ?_ ?_
    · rw [Finset.disjoint_left]
      intro t h1 h2
      rcases mem_insert.mp h1 with h1 | h1 <;> rcases mem_insert.mp h2 with h2 | h2
      · exact huv (h1.symm.trans h2)
      · exact (neY t h2).1 h1
      · exact (neX t h1).2 h2
      · exact XYne t h1 t h2 rfl
    · intro a ha b hb
      rcases mem_insert.mp ha with rfl | ha <;> rcases mem_insert.mp hb with rfl | hb
      · exact nuv
      · exact fun h => (Yv b hb).2 h.symm
      · exact Xv a ha
      · exact nXY a ha b hb
    · intro c hc b hb
      refine hj c hc b ?_
      rcases mem_union.mp hb with hb | hb <;> rcases mem_insert.mp hb with rfl | hb
      · exact hu
      · exact XB b hb
      · exact hv
      · exact YB b hb
  have hcov : ∀ w ∈ B, w = u ∨ w = v ∨ w ∈ D := fun w hw => by
    rw [mD]; tauto
  obtain ⟨y₀, hy₀⟩ := hYne
  obtain ⟨x₀, hx₀, x₁, hx₁, hxx⟩ := one_lt_card.mp (show 1 < X.card by omega)
  have nx₀ := (mD x₀).mp (XD hx₀)
  have nx₁ := (mD x₁).mp (XD hx₁)
  have ny₀ := (mD y₀).mp (YD hy₀)
  have h1 := cross x₁ hx₁ y₀ hy₀ u hu v hv nx₁.2.1.symm ny₀.2.1.symm nx₁.2.2.symm ny₀.2.2.symm
    huv nuv x₀ nx₀.1 hxx (XYne x₀ hx₀ y₀ hy₀) nx₀.2.1 nx₀.2.2
  by_cases h2 : G.Adj x₀ u
  · exact last u v hu hv huv nuv (fun w hw => ((mD w).mp hw).2) hcov x₀ hx₀ h2
  · have h3 : G.Adj x₀ v := by by_contra h; exact h2 (h1.mpr h)
    exact last v u hv hu huv.symm (fun h => nuv h.symm)
      (fun w hw => ⟨((mD w).mp hw).2.2, ((mD w).mp hw).2.1⟩)
      (fun w hw => by have := hcov w hw; tauto) x₀ hx₀ h3

/-- A triangle joined to six vertices must have a further common neighbour. -/
theorem no_K3_join_six (hG : ChildMinimal G) {C B : Finset V} (hC : C.card = 3) (hcl : CliqueOn G C)
    (hB : B.card = 6) (hj : ∀ c ∈ C, ∀ b ∈ B, G.Adj c b)
    (hno : ∀ z, z ∉ C → z ∉ B → ∃ c ∈ C, ¬ G.Adj c z) : False := by
  classical
  obtain ⟨R, hR⟩ : ∃ R, R = univ \ (C ∪ B) := ⟨_, rfl⟩
  have mR : ∀ v, v ∈ R ↔ v ∉ C ∧ v ∉ B := fun v => by rw [hR]; simp
  have BR : ∀ v ∈ B, v ∉ R := fun v hv h => ((mR v).mp h).2 hv
  obtain ⟨c₀, hc₀⟩ : C.Nonempty := card_pos.mp (by omega)
  have dR : ∀ b ∈ B, degIn G R b + degIn G B b ≤ 6 := fun b hb => by
    rw [hR]; exact join_deg hG hC hj hb
  have K5 : ∀ K ⊆ B, K.card = 5 → ¬ CliqueOn G K := fun K hK h5 hKc =>
    join_no_K5 hG hC hcl (by omega) hj hK h5 hKc
  have uniq : ∀ c ∈ C, ∀ t t', t ∉ C → t ∉ B → t' ∉ C → t' ∉ B → G.Adj c t → G.Adj c t' →
      t = t' := by
    intro c hc t t' a1 a2 a3 a4 a5 a6
    by_contra h
    have h1 := deg_compl hG C c
    have h2 := clique_degIn hcl hc
    have h3 : insert t (insert t' B) ⊆ anchors G (univ \ C) c := by
      refine insert_subset (mem_anchors.mpr ⟨by simp [a1], a5⟩)
        (insert_subset (mem_anchors.mpr ⟨by simp [a3], a6⟩) fun b hb => ?_)
      exact mem_anchors.mpr ⟨by simp [join_notMem hj hb], hj c hc b hb⟩
    have h4 := card_le_card h3
    rw [card_insert_of_notMem (by simp [h, a2]), card_insert_of_notMem a4] at h4
    unfold degIn at h1 h2
    omega
  -- one repeated pair: all of `C` sees one further colour
  have A0 : ∀ u ∈ B, ∀ v ∈ B, u ≠ v → ∀ g, Good G g (R ∪ {u, v}) → g u = g v →
      ∃ d, ∀ c ∈ C, ∃ t, t ∉ C ∧ t ∉ B ∧ G.Adj c t ∧ g t = d := by
    intro u hu v hv huv g hg hguv
    rw [hR] at hg
    have h1 : ({u, v} : Finset V) ⊆ B := insert_subset hu (singleton_subset_iff.mpr hv)
    refine join_finish hG hC hcl (by omega) hj h1 hg ?_
    rw [card_sdiff_of_subset h1, card_pair huv, image_insert, image_singleton, hguv,
      pair_eq_singleton, card_singleton]
    omega
  -- for any colouring of `R`: such a colour, or `B` is two cliques
  have A1 : ∀ g, Good G g R → (∃ d, ∀ c ∈ C, ∃ t, t ∉ C ∧ t ∉ B ∧ G.Adj c t ∧ g t = d) ∨
      ∀ w ∈ B, ∀ w' ∈ B, w ≠ w' → ¬ G.Adj w w' → ∀ t ∈ B, t ≠ w → t ≠ w' →
        (G.Adj t w ↔ ¬ G.Adj t w') := by
    intro g hg
    by_cases h : ∃ d, ∀ c ∈ C, ∃ t, t ∉ C ∧ t ∉ B ∧ G.Adj c t ∧ g t = d
    · exact Or.inl h
    right
    intro w hw w' hw' hww nww
    refine (two_cliques (G := G) (D := B) (L := fun b => range 8 \ seen G g R b)
      (P := range 8) (by rw [card_range]; omega) (fun _ _ => sdiff_subset) ?_ ?_
      hw hw' hww nww).2.2
    · intro b hb
      have h1 := card_left (G := G) (g := g) (R := R) b
      have h2 := dR b hb
      omega
    · intro x hx y hy hxy nxy
      rw [Finset.disjoint_left]
      intro a ha ha'
      obtain ⟨g', h1, h2, h3, h4⟩ := colour_pair hg (BR x hx) (BR y hy) hxy nxy
        (mem_range.mp (mem_sdiff.mp ha).1) (mem_sdiff.mp ha).2 (mem_sdiff.mp ha').2
      obtain ⟨d, hd⟩ := A0 x hx y hy hxy g' h2 (h3.trans h4.symm)
      refine h ⟨d, fun c hc => ?_⟩
      obtain ⟨t, t1, t2, t3, t4⟩ := hd c hc
      exact ⟨t, t1, t2, t3, (h1 t ((mR t).mpr ⟨t1, t2⟩)).symm.trans t4⟩
  obtain ⟨p, hp, q, hq, hpq, npq⟩ : ∃ p ∈ B, ∃ q ∈ B, p ≠ q ∧ ¬ G.Adj p q := by
    by_contra h
    push Not at h
    obtain ⟨K, hK, hK5⟩ := exists_subset_card_eq (show 5 ≤ B.card by omega)
    exact K5 K hK hK5 fun a ha b hb hab => h a (hK ha) b (hK hb) hab
  -- two outside neighbours of `C`
  obtain ⟨c₁, hc₁, c₂, hc₂, z₁, z₂, z1C, z1B, z2C, z2B, cz₁, cz₂, hz⟩ : ∃ c₁ ∈ C, ∃ c₂ ∈ C,
      ∃ z₁ z₂, z₁ ∉ C ∧ z₁ ∉ B ∧ z₂ ∉ C ∧ z₂ ∉ B ∧ G.Adj c₁ z₁ ∧ G.Adj c₂ z₂ ∧ z₁ ≠ z₂ := by
    have step : (∃ g : V → ℕ, ∃ d, ∀ c ∈ C, ∃ t, t ∉ C ∧ t ∉ B ∧ G.Adj c t ∧ g t = d) := by
      obtain ⟨g, g1, g2⟩ := hG.colOn (R := R) (by
        intro h
        have : c₀ ∈ R := by rw [h]; exact mem_univ _
        exact ((mR c₀).mp this).1 hc₀)
      rcases A1 g ⟨g1, g2⟩ with h | h
      · exact ⟨g, h⟩
      · have h1 : (B.erase p).erase q ⊆ anchors G B p ∪ anchors G B q := by
          intro t ht
          obtain ⟨a1, a2⟩ := mem_erase.mp ht
          obtain ⟨a3, a4⟩ := mem_erase.mp a2
          have := h p hp q hq hpq npq t a4 a3 a1
          by_cases h' : G.Adj t p
          · exact mem_union_left _ (mem_anchors.mpr ⟨a4, h'.symm⟩)
          · refine mem_union_right _ (mem_anchors.mpr ⟨a4, ?_⟩)
            by_contra h''
            exact h' (this.mpr fun h => h'' h.symm)
        have h2 := (card_le_card h1).trans (card_union_le _ _)
        rw [card_erase_of_mem (mem_erase.mpr ⟨hpq.symm, hq⟩), card_erase_of_mem hp, hB] at h2
        have h3 := dR p hp
        have h4 := dR q hq
        have h5 := nb_pair_le (G := G) (X := R) (x := p) (y := q)
        obtain ⟨g', h6, h7⟩ := merge_pair hG (BR p hp) (BR q hq) hpq npq (by
          unfold degIn at h3 h4 h5
          omega)
        exact ⟨g', A0 p hp q hq hpq g' h6 h7⟩
    obtain ⟨g, d, h⟩ := step
    obtain ⟨t, t1, t2, t3, -⟩ := h c₀ hc₀
    obtain ⟨c₁, hc₁, hn⟩ := hno t t1 t2
    obtain ⟨t', t1', t2', t3', -⟩ := h c₁ hc₁
    exact ⟨c₀, hc₀, c₁, hc₁, t, t', t1, t2, t1', t2', t3, t3', fun e => hn (e ▸ t3')⟩
  -- different colours on `z₁`, `z₂` rule out a common further colour
  have nocol : ∀ g : V → ℕ, g z₁ ≠ g z₂ →
      ¬ ∃ d, ∀ c ∈ C, ∃ t, t ∉ C ∧ t ∉ B ∧ G.Adj c t ∧ g t = d := by
    rintro g hgz ⟨d, h⟩
    obtain ⟨t, t1, t2, t3, t4⟩ := h c₁ hc₁
    obtain ⟨t', u1, u2, u3, u4⟩ := h c₂ hc₂
    rw [uniq c₁ hc₁ t z₁ t1 t2 z1C z1B t3 cz₁] at t4
    rw [uniq c₂ hc₂ t' z₂ u1 u2 z2C z2B u3 cz₂] at u4
    exact hgz (t4.trans u4.symm)
  -- so `B` is the disjoint union of two cliques
  have hBx : ∀ w ∈ B, ∀ w' ∈ B, w ≠ w' → ¬ G.Adj w w' → ∀ t ∈ B, t ≠ w → t ≠ w' →
      (G.Adj t w ↔ ¬ G.Adj t w') := by
    rcases sep hG (C := C ∪ B) (S := ∅) (z₁ := z₁) (z₂ := z₂) (by simp [z1C, z1B])
      (by simp [z2C, z2B]) (notMem_empty _) (notMem_empty _) hz (disjoint_empty_left _) indep_empty
      (mem_union_left _ hc₁) cz₁ (mem_union_left _ hc₂) cz₂ (by simp [nb_empty]) (by simp) with
      ⟨g, hg, -, hgz⟩ | ⟨A, -, hA7, hAc, hAz⟩ | ⟨K, hK, hK8, -⟩
    · rw [← hR] at hg
      exact (A1 g hg).resolve_left (nocol g hgz)
    · exact (no_K9_minus_edge hG hA7 hAc hz (fun a ha => (hAz a ha).1)
        (fun a ha => (hAz a ha).2)).elim
    · rw [nb_empty, subset_empty] at hK
      rw [hK, card_empty] at hK8
      omega
  obtain ⟨X, Y, hXY, dXY, cX, cY, nXY, -, hYne, hle⟩ := split_two hBx hp hq hpq npq
  have hcard := card_union_of_disjoint dXY
  rw [hXY, hB] at hcard
  have XB : X ⊆ B := by rw [← hXY]; exact subset_union_left
  have YB : Y ⊆ B := by rw [← hXY]; exact subset_union_right
  have hX4 : X.card ≤ 4 := by
    by_contra h
    obtain ⟨K, hK, hK5⟩ := exists_subset_card_eq (show 5 ≤ X.card by omega)
    exact K5 K (hK.trans XB) hK5 (clique_mono cX hK)
  have dX : ∀ x ∈ X, (anchors G R x).card + X.card ≤ 7 := by
    intro x hx
    have h1 := dR x (XB hx)
    have h2 := clique_degIn cX hx
    have h3 := degIn_mono (G := G) XB x
    unfold degIn at *
    omega
  have dY : ∀ y ∈ Y, (anchors G R y).card + Y.card ≤ 7 := by
    intro y hy
    have h1 := dR y (YB hy)
    have h2 := clique_degIn cY hy
    have h3 := degIn_mono (G := G) YB y
    unfold degIn at *
    omega
  -- merging any pair across `X`, `Y` must create a 9-clique
  have main : ∀ x ∈ X, ∀ y ∈ Y, ∃ K, K.card = 8 ∧ K = anchors G R x ∪ anchors G R y ∧
      z₁ ∈ K ∧ z₂ ∈ K ∧ CliqueOn G (K.erase z₁) ∧ CliqueOn G (K.erase z₂) := by
    intro x hx y hy
    have hxy : x ≠ y := fun e => Finset.disjoint_left.mp dXY hx (e ▸ hy)
    have hxB := XB hx
    have hyB := YB hy
    have xC := join_notMem hj hxB
    have yC := join_notMem hj hyB
    have e1 : univ \ ((C ∪ B) \ {x, y}) = R ∪ {x, y} := by
      ext t
      simp only [mem_sdiff, mem_univ, true_and, mem_union, mem_insert, mem_singleton, mR]
      tauto
    have e2 : (R ∪ {x, y}) \ {x, y} = R := by
      ext t
      simp only [mem_sdiff, mem_union, mem_insert, mem_singleton]
      constructor
      · tauto
      · intro h
        refine ⟨Or.inl h, ?_⟩
        rintro (rfl | rfl)
        · exact BR _ hxB h
        · exact BR _ hyB h
    have e3 : nb G R {x, y} = anchors G R x ∪ anchors G R y := by
      ext v; simp [mem_nb, mem_anchors, and_or_left]
    have h1 := card_union_le (anchors G R x) (anchors G R y)
    have h2 := dX x hx
    have h3 := dY y hy
    have zpair : ∀ z, z ∉ B → z ∉ ({x, y} : Finset V) := by
      intro z hz h
      simp only [mem_insert, mem_singleton] at h
      rcases h with rfl | rfl
      · exact hz hxB
      · exact hz hyB
    have cm : ∀ c ∈ C, c ∈ (C ∪ B) \ {x, y} := by
      intro c hc
      simp only [mem_sdiff, mem_union, mem_insert, mem_singleton, hc, true_or, true_and]
      rintro (rfl | rfl)
      · exact xC hc
      · exact yC hc
    have hs := sep hG (C := (C ∪ B) \ {x, y}) (S := {x, y}) (z₁ := z₁) (z₂ := z₂)
      (by simp [z1C, z1B]) (by simp [z2C, z2B]) (zpair z₁ z1B) (zpair z₂ z2B) hz disjoint_sdiff
      (indep_pair (nXY x hx y hy)) (cm c₁ hc₁) cz₁ (cm c₂ hc₂) cz₂
      (by rw [e1, e2, e3]; omega) (by rw [card_pair hxy]; omega)
    rw [e1, e2, e3] at hs
    rcases hs with ⟨g, hg, hgS, hgz⟩ | ⟨A, -, hA7, hAc, hAz⟩ | ⟨K, hK, hK8, k1, k2⟩
    · exact (nocol g hgz (A0 x hxB y hyB hxy g hg (hgS x (by simp) y (by simp)))).elim
    · exact (no_K9_minus_edge hG hA7 hAc hz (fun a ha => (hAz a ha).1)
        (fun a ha => (hAz a ha).2)).elim
    · have hKe := eq_of_subset_of_card_le hK (by omega)
      have hncl : ¬ CliqueOn G K := by
        intro h
        have xK : x ∉ K := fun h' => by
          rcases mem_union.mp (hK h') with h' | h' <;> exact BR x hxB (mem_anchors.mp h').1
        have yK : y ∉ K := fun h' => by
          rcases mem_union.mp (hK h') with h' | h' <;> exact BR y hyB (mem_anchors.mp h').1
        have a1 := eight_clique hG hK8 h xK
        have a2 := eight_clique hG hK8 h yK
        have a3 : K ⊆ anchors G K x ∪ anchors G K y := by
          intro t ht
          rcases mem_union.mp (hK ht) with h' | h'
          · exact mem_union_left _ (mem_anchors.mpr ⟨ht, (mem_anchors.mp h').2⟩)
          · exact mem_union_right _ (mem_anchors.mpr ⟨ht, (mem_anchors.mp h').2⟩)
        have a4 := (card_le_card a3).trans (card_union_le _ _)
        unfold degIn at a1 a2
        omega
      refine ⟨K, hK8, hKe, ?_, ?_, k1, k2⟩
      · by_contra h
        rw [erase_eq_of_notMem h] at k1
        exact hncl k1
      · by_contra h
        rw [erase_eq_of_notMem h] at k2
        exact hncl k2
  -- a vertex of `R` seen from `x` and `y` is adjacent to exactly one of them
  have disj : ∀ x ∈ X, ∀ y ∈ Y, ∀ t, t ∈ anchors G R x → t ∉ anchors G R y := by
    intro x hx y hy t h1 h2
    obtain ⟨K, hK8, hK, -⟩ := main x hx y hy
    have h3 := card_union_add_card_inter (anchors G R x) (anchors G R y)
    rw [← hK] at h3
    have h4 := card_pos.mpr ⟨t, mem_inter.mpr ⟨h1, h2⟩⟩
    have h5 := dX x hx
    have h6 := dY y hy
    omega
  obtain ⟨y₀, hy₀⟩ := hYne
  -- `z₁` has at most two neighbours in `B`, hence is adjacent to all of `Y`, none of `X`
  have side : ∀ z z' c, c ∈ C → G.Adj c z → z ≠ z' → (∀ x ∈ X, ∀ y ∈ Y, ∃ K, K.card = 8 ∧
      K = anchors G R x ∪ anchors G R y ∧ z ∈ K ∧ z' ∈ K ∧ CliqueOn G (K.erase z')) →
      (∀ x ∈ X, z ∉ anchors G R x) ∧ (∀ y ∈ Y, z ∈ anchors G R y) ∧
        degIn G R z + Y.card ≤ 8 ∧ 6 ≤ degIn G R z := by
    intro z z' c hc hcz hzz hmain
    obtain ⟨x₀, hx₀⟩ : X.Nonempty := card_pos.mp (by omega)
    have six : 6 ≤ degIn G R z := by
      obtain ⟨K, hK8, hK, h1, h2, h3⟩ := hmain x₀ hx₀ y₀ hy₀
      have h4 : (K.erase z').erase z ⊆ R := by
        intro t ht
        have := (mem_erase.mp (mem_erase.mp ht).2).2
        rw [hK] at this
        rcases mem_union.mp this with h | h <;> exact (mem_anchors.mp h).1
      have h5 := le_degIn_of_subset (G := G) (v := z) h4 fun t ht =>
        h3 z (mem_erase.mpr ⟨hzz, h1⟩) t (mem_erase.mp ht).2 (mem_erase.mp ht).1.symm
      rw [card_erase_of_mem (mem_erase.mpr ⟨hzz, h1⟩), card_erase_of_mem h2, hK8] at h5
      omega
    have small : ∀ S ⊆ B, (∀ s ∈ S, G.Adj z s) → degIn G R z + S.card ≤ 8 := by
      intro S hS hzS
      have h1 := deg_compl hG (C ∪ B) z
      rw [← hR] at h1
      have h2 : insert c S ⊆ C ∪ B := insert_subset (mem_union_left _ hc)
        (hS.trans subset_union_right)
      have h3 := le_degIn_of_subset (G := G) (v := z) h2 (by
        intro s hs
        rcases mem_insert.mp hs with rfl | hs
        · exact hcz.symm
        · exact hzS s hs)
      rw [card_insert_of_notMem fun h => join_notMem hj (hS h) hc] at h3
      omega
    have hzX : ∀ x ∈ X, z ∉ anchors G R x := by
      intro x hx h
      have h1 : ∀ x' ∈ X, G.Adj z x' := by
        intro x' hx'
        obtain ⟨K, -, hK, h2, -⟩ := hmain x' hx' y₀ hy₀
        rw [hK] at h2
        exact (mem_anchors.mp ((mem_union.mp h2).resolve_right (disj x hx y₀ hy₀ z h))).2.symm
      have := small X XB h1
      omega
    have hzY : ∀ y ∈ Y, z ∈ anchors G R y := by
      intro y hy
      obtain ⟨K, -, hK, h2, -⟩ := hmain x₀ hx₀ y hy
      rw [hK] at h2
      exact (mem_union.mp h2).resolve_left (hzX x₀ hx₀)
    exact ⟨hzX, hzY, small Y YB fun y hy => (mem_anchors.mp (hzY y hy)).2.symm, six⟩
  obtain ⟨-, zY₁, n₁, s₁⟩ := side z₁ z₂ c₁ hc₁ cz₁ hz fun x hx y hy => by
    obtain ⟨K, a1, a2, a3, a4, -, a6⟩ := main x hx y hy
    exact ⟨K, a1, a2, a3, a4, a6⟩
  obtain ⟨-, zY₂, -, -⟩ := side z₂ z₁ c₂ hc₂ cz₂ hz.symm fun x hx y hy => by
    obtain ⟨K, a1, a2, a3, a4, a5, -⟩ := main x hx y hy
    exact ⟨K, a1, a2, a4, a3, a5⟩
  -- now `|X| = 4`, `|Y| = 2`; the six other vertices of `K` do not depend on `x`
  have hK6 : ∀ x ∈ X, ∀ K, K.card = 8 → z₁ ∈ K → z₂ ∈ K → K = anchors G R x ∪ anchors G R y₀ →
      CliqueOn G (K.erase z₂) → (K.erase z₂).erase z₁ = anchors G R z₁ := by
    intro x _ K a1 a2 a3 a4 a5
    refine eq_of_subset_of_card_le ?_ ?_
    · intro t ht
      obtain ⟨b1, b2⟩ := mem_erase.mp ht
      refine mem_anchors.mpr ⟨?_, a5 z₁ (mem_erase.mpr ⟨hz, a2⟩) t b2 b1.symm⟩
      have := (mem_erase.mp b2).2
      rw [a4] at this
      rcases mem_union.mp this with h | h <;> exact (mem_anchors.mp h).1
    · rw [card_erase_of_mem (mem_erase.mpr ⟨hz, a2⟩), card_erase_of_mem a3, a1]
      unfold degIn at n₁
      omega
  obtain ⟨x₀, hx₀⟩ : X.Nonempty := card_pos.mp (by omega)
  obtain ⟨K, a1, a2, a3, a4, a5, a6⟩ := main x₀ hx₀ y₀ hy₀
  have hA := hK6 x₀ hx₀ K a1 a3 a4 a2 a6
  have cA : (anchors G R z₁).card = 6 := by
    rw [← hA, card_erase_of_mem (mem_erase.mpr ⟨hz, a3⟩), card_erase_of_mem a4, a1]
  obtain ⟨t, ht, hty⟩ : ∃ t ∈ anchors G R z₁, t ∉ ((anchors G R y₀).erase z₂).erase z₁ := by
    refine exists_mem_notMem_of_card_lt_card ?_
    rw [card_erase_of_mem (mem_erase.mpr ⟨hz, zY₁ y₀ hy₀⟩), card_erase_of_mem (zY₂ y₀ hy₀)]
    have := dY y₀ hy₀
    omega
  have ht' := ht
  rw [← hA] at ht'
  obtain ⟨t1, t2⟩ := mem_erase.mp ht'
  obtain ⟨t3, t4⟩ := mem_erase.mp t2
  have htY : t ∉ anchors G R y₀ := fun h =>
    hty (mem_erase.mpr ⟨t1, mem_erase.mpr ⟨t3, h⟩⟩)
  have htX : ∀ x ∈ X, G.Adj t x := by
    intro x hx
    obtain ⟨K', b1, b2, b3, b4, -, b6⟩ := main x hx y₀ hy₀
    have h1 := hK6 x hx K' b1 b3 b4 b2 b6
    have h2 : t ∈ K' := by
      have := ht
      rw [← h1] at this
      exact (mem_erase.mp (mem_erase.mp this).2).2
    rw [b2] at h2
    exact (mem_anchors.mp ((mem_union.mp h2).resolve_right htY)).2.symm
  have htK : ∀ s ∈ K.erase t, G.Adj t s := by
    intro s hs
    obtain ⟨h1, h2⟩ := mem_erase.mp hs
    by_cases e : s = z₂
    · rw [e]
      exact a5 t (mem_erase.mpr ⟨t1, t4⟩) z₂ (mem_erase.mpr ⟨hz.symm, a4⟩) t3
    · exact a6 t t2 s (mem_erase.mpr ⟨e, h2⟩) h1.symm
  have hdis : Disjoint (K.erase t) X := by
    rw [Finset.disjoint_left]
    intro s h1 h2
    have := (mem_erase.mp h1).2
    rw [a2] at this
    rcases mem_union.mp this with h | h <;> exact BR s (XB h2) (mem_anchors.mp h).1
  have h1 := le_degIn_of_subset (G := G) (v := t) (subset_univ (K.erase t ∪ X)) (by
    intro s hs
    rcases mem_union.mp hs with hs | hs
    · exact htK s hs
    · exact htX s hs)
  rw [card_union_of_disjoint hdis, card_erase_of_mem t4, a1, degIn_univ] at h1
  have := hG.degree_le t
  omega

end MuleLemmas

/-- **Cranston–Rabern, Lemma 2.16** at `Δ = 9`: no triangle of a mule has six common
neighbours. -/
theorem ChildMinimal.noSix {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : ChildMinimal G) : NoSix G := by
  intro a b c hab hac hbc S hS
  by_contra hlt
  obtain ⟨B, hBS, hB⟩ := exists_subset_card_eq (show 6 ≤ S.card by omega)
  have hC : ({a, b, c} : Finset V).card = 3 := card_eq_three.mpr
    ⟨a, b, c, hab.ne, hac.ne, hbc.ne, rfl⟩
  have hcl : CliqueOn G {a, b, c} := by
    intro u hu v hv huv
    simp only [mem_insert, mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      first
      | exact absurd rfl huv
      | assumption
      | (apply SimpleGraph.Adj.symm; assumption)
  have hj : ∀ u ∈ ({a, b, c} : Finset V), ∀ s ∈ B, G.Adj u s := by
    intro u hu s hs
    obtain ⟨h1, h2, h3⟩ := hS s (hBS hs)
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact h1.symm
    · exact h2.symm
    · exact h3.symm
  by_cases h : ∀ z, z ∉ ({a, b, c} : Finset V) → z ∉ B → ∃ u ∈ ({a, b, c} : Finset V), ¬ G.Adj u z
  · exact MuleLemmas.no_K3_join_six hG hC hcl hB hj h
  · push Not at h
    obtain ⟨z, -, hzB, hz⟩ := h
    refine MuleLemmas.no_K3_join_seven hG hC hcl (B := insert z B)
      (by rw [card_insert_of_notMem hzB, hB]) ?_
    intro u hu s hs
    rcases mem_insert.mp hs with rfl | hs
    · exact hz u hu
    · exact hj u hu s hs

namespace MuleLemmas

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Adding one edge -/

/-- Adding one edge to a mule creates no 9-clique. -/
theorem edge_no_K9 (hG : ChildMinimal G) {x y : V} (hxy : x ≠ y) {K : Finset V} (hK : K.card = 9)
    (hcl : CliqueOn (G ⊔ SimpleGraph.edge x y) K) : False := by
  have old : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a = x ∧ b = y ∨ a = y ∧ b = x) ∨ G.Adj a b := by
    intro a ha b hb hab
    have := hcl a ha b hb hab
    rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj] at this
    tauto
  by_cases hx : x ∈ K
  · by_cases hy : y ∈ K
    · refine no_K9_minus_edge hG (C := (K.erase x).erase y) (x := x) (y := y) ?_ ?_ hxy ?_ ?_
      · rw [card_erase_of_mem (mem_erase.mpr ⟨hxy.symm, hy⟩), card_erase_of_mem hx, hK]
      · intro a ha b hb hab
        obtain ⟨a1, a2⟩ := mem_erase.mp ha
        obtain ⟨b1, b2⟩ := mem_erase.mp hb
        have := old a (mem_erase.mp a2).2 b (mem_erase.mp b2).2 hab
        tauto
      · intro a ha
        obtain ⟨a1, a2⟩ := mem_erase.mp ha
        have := old a (mem_erase.mp a2).2 x hx (mem_erase.mp a2).1
        tauto
      · intro a ha
        obtain ⟨a1, a2⟩ := mem_erase.mp ha
        have := old a (mem_erase.mp a2).2 y hy a1
        have := (mem_erase.mp a2).1
        tauto
    · refine no_K9 hG hK fun a ha b hb hab => (old a ha b hb hab).resolve_left ?_
      rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact hy (h ▸ hb)
      · exact hy (h ▸ ha)
  · refine no_K9 hG hK fun a ha b hb hab => (old a ha b hb hab).resolve_left ?_
    rintro (⟨h, -⟩ | ⟨-, h⟩)
    · exact hx (h ▸ ha)
    · exact hx (h ▸ hb)

omit [Fintype V] in
/-- Adding the edge `xy` raises degrees only at `x` and `y`, and by at most one. -/
theorem edge_degIn (R : Finset V) (x y v : V) [DecidableRel (G ⊔ SimpleGraph.edge x y).Adj] :
    degIn (G ⊔ SimpleGraph.edge x y) R v ≤ degIn G R v + (if v = x ∨ v = y then 1 else 0) := by
  have old : ∀ b, (G ⊔ SimpleGraph.edge x y).Adj v b → (v = x ∧ b = y ∨ v = y ∧ b = x) ∨
      G.Adj v b := by
    intro b h
    rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj] at h
    tauto
  by_cases h : v = x ∨ v = y
  · simp only [h, ite_true]
    obtain ⟨w, hw⟩ : ∃ w, ∀ b, (v = x ∧ b = y ∨ v = y ∧ b = x) → b = w ∨ G.Adj v b := by
      by_cases e : v = x
      · by_cases e' : v = y
        · exact ⟨x, fun b hb => Or.inl (by rcases hb with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h]; rw [← e, e'])⟩
        · exact ⟨y, fun b hb => by tauto⟩
      · exact ⟨x, fun b hb => by tauto⟩
    refine (card_le_card (t := insert w (anchors G R v)) ?_).trans (card_insert_le _ _)
    intro b hb
    obtain ⟨h1, h2⟩ := mem_anchors.mp hb
    rw [mem_insert, mem_anchors]
    rcases old b h2 with h3 | h3
    · rcases hw b h3 with h4 | h4
      · exact Or.inl h4
      · exact Or.inr ⟨h1, h4⟩
    · exact Or.inr ⟨h1, h3⟩
  · simp only [h, ite_false, add_zero]
    refine card_le_card fun b hb => ?_
    obtain ⟨h1, h2⟩ := mem_anchors.mp hb
    refine mem_anchors.mpr ⟨h1, (old b h2).resolve_left ?_⟩
    tauto

/-- Two outside vertices cannot cover an 8-clique. -/
theorem no_cover (hG : ChildMinimal G) {K : Finset V} (h8 : K.card = 8) (hcl : CliqueOn G K)
    {u v : V} (hu : u ∉ K) (hv : v ∉ K) (h : ∀ w ∈ K, G.Adj u w ∨ G.Adj v w) : False := by
  have h1 := eight_clique hG h8 hcl hu
  have h2 := eight_clique hG h8 hcl hv
  have h3 : K ⊆ anchors G K u ∪ anchors G K v := by
    intro w hw
    rcases h w hw with h | h
    · exact mem_union_left _ (mem_anchors.mpr ⟨hw, h⟩)
    · exact mem_union_right _ (mem_anchors.mpr ⟨hw, h⟩)
  have h4 := (card_le_card h3).trans (card_union_le _ _)
  unfold degIn at h1 h2
  omega

end MuleLemmas

open MuleLemmas

/-! ## The statements, for child-minimal graphs -/

namespace ChildMinimal

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- CR 2.11 at `Δ = 9`: a vertex outside an 8-clique has at most one neighbour in it. -/
theorem degIn_eight_le_one (hG : ChildMinimal G) :
    ∀ K : Finset V, G.IsNClique 8 K → ∀ v ∉ K, degIn G K v ≤ 1 := fun _ hK _ hv =>
  eight_clique hG hK.card_eq (fun _ ha _ hb hab => hK.isClique ha hb hab) hv

/-- Distinct 8-cliques are disjoint. -/
theorem eight_disjoint (hG : ChildMinimal G) {K L : Finset V} (hK : G.IsNClique 8 K)
    (hL : G.IsNClique 8 L) (hne : K ≠ L) : Disjoint K L := by
  rw [Finset.disjoint_left]
  intro t h1 h2
  obtain ⟨z, hz, hzK⟩ : ∃ z ∈ L, z ∉ K := by
    by_contra h
    push Not at h
    exact hne (eq_of_subset_of_card_le h (by rw [hK.card_eq, hL.card_eq])).symm
  have h3 := hG.degIn_eight_le_one K hK z hzK
  have h4 : (K ∩ L).card ≤ 1 := (le_degIn_of_subset (G := G) inter_subset_left fun u hu =>
    hL.isClique hz (mem_inter.mp hu).2 fun e => hzK (e ▸ (mem_inter.mp hu).1)).trans h3
  have h5 := card_union_add_card_inter K L
  have h6 := le_degIn_of_subset (G := G) (v := t) (subset_univ ((K ∪ L).erase t)) (by
    intro u hu
    obtain ⟨h7, h8⟩ := mem_erase.mp hu
    rcases mem_union.mp h8 with h | h
    · exact hK.isClique h1 h h7.symm
    · exact hL.isClique h2 h h7.symm)
  rw [card_erase_of_mem (mem_union_left _ h1), degIn_univ] at h6
  have h7 := hG.degree_le t
  rw [hK.card_eq, hL.card_eq] at h5
  omega

/-- CR 2.5 at `Δ = 9`: no two vertices are joined to a 7-clique (no `K₉` minus an edge). -/
theorem no_K9_minus_edge (hG : ChildMinimal G) {C : Finset V} (hC : G.IsNClique 7 C) {x y : V}
    (hxy : x ≠ y) (hx : ∀ c ∈ C, G.Adj c x) (hy : ∀ c ∈ C, G.Adj c y) : False :=
  MuleLemmas.no_K9_minus_edge hG hC.card_eq (fun _ ha _ hb hab => hC.isClique ha hb hab) hxy hx hy

/-- CR 2.8 and 2.9 at `Δ = 9`, and more: no three vertices are joined to a 6-clique. -/
theorem no_K6_join_three (hG : ChildMinimal G) {C : Finset V} (hC : G.IsNClique 6 C) {p q r : V}
    (hp : ∀ c ∈ C, G.Adj c p) (hq : ∀ c ∈ C, G.Adj c q) (hr : ∀ c ∈ C, G.Adj c r)
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) : False :=
  MuleLemmas.no_K6_join_three hG hC.card_eq (fun _ ha _ hb hab => hC.isClique ha hb hab)
    hp hq hr pq pr qr

/-- CR 2.10 at `Δ = 9`: no `K_r ∨ (K₁ + K_{8-r})` with `r ≥ 2`, where `A` is the `K_r`, `M` the
`K_{8-r}` and `z` the `K₁`.  That `z` has no neighbour in `M` is not needed. -/
theorem no_join_point_add_clique (hG : ChildMinimal G) {A M : Finset V} {z : V} (hAM : Disjoint A M)
    (h8 : A.card + M.card = 8) (h2 : 2 ≤ A.card) (hcl : G.IsClique ↑(A ∪ M)) (hz : z ∉ A ∪ M)
    (hA : ∀ a ∈ A, G.Adj z a) : False := by
  have h1 := hG.degIn_eight_le_one (A ∪ M) ⟨hcl, by rw [card_union_of_disjoint hAM, h8]⟩ z hz
  have h3 := le_degIn_of_subset (G := G) (subset_union_left (s₁ := A) (s₂ := M)) hA
  omega

/-- CR 2.12 at `Δ = 9`: no `K₄` has five common neighbours. -/
theorem card_le_four (hG : ChildMinimal G) {a b c d : V} (hab : G.Adj a b) (hac : G.Adj a c)
    (had : G.Adj a d) (hbc : G.Adj b c) (hbd : G.Adj b d) (hcd : G.Adj c d) (S : Finset V)
    (hS : ∀ s ∈ S, G.Adj s a ∧ G.Adj s b ∧ G.Adj s c ∧ G.Adj s d) : S.card ≤ 4 := by
  have hd : d ∉ S := fun h => G.loopless.irrefl d (hS d h).2.2.2
  have h := hG.noSix a b c hab hac hbc (insert d S) (by
    intro s hs
    rcases mem_insert.mp hs with rfl | hs
    · exact ⟨had.symm, hbd.symm, hcd.symm⟩
    · exact ⟨(hS s hs).1, (hS s hs).2.1, (hS s hs).2.2.1⟩)
  rw [card_insert_of_notMem hd] at h
  omega

/-- CR 2.6 at `Δ = 9`, **different colours**: two vertices with at most eight neighbours in a proper
subset `R` get different colours in some 8-colouring of `G[R]`. -/
theorem exists_ne (hG : ChildMinimal G) {R : Finset V} (hR : R ≠ univ) {x y : V} (hx : x ∈ R)
    (hy : y ∈ R) (hxy : x ≠ y) (dx : degIn G R x ≤ 8) (dy : degIn G R y ≤ 8) :
    ∃ c : V → ℕ, (∀ v ∈ R, c v < 8) ∧ (∀ u ∈ R, ∀ v ∈ R, G.Adj u v → c u ≠ c v) ∧ c x ≠ c y := by
  classical
  obtain ⟨c, h1, h2⟩ := hG.colOn_of_le (G ⊔ SimpleGraph.edge x y)
    (fun u v h => by rw [SimpleGraph.sup_adj]; exact Or.inl h) hR
    (by
      intro v _
      have h := edge_degIn (G := G) R x y v
      have h' := (degIn_le_degree R v).trans (hG.degree_le v)
      by_cases e : v = x ∨ v = y
      · simp only [e, ite_true] at h
        rcases e with rfl | rfl <;> omega
      · simp only [e, ite_false] at h
        omega)
    (fun K _ hK => edge_no_K9 hG hxy hK.card_eq fun a ha b hb hab => hK.isClique ha hb hab)
  refine ⟨c, h1, fun u hu v hv huv => h2 u hu v hv (by rw [SimpleGraph.sup_adj]; exact Or.inl huv),
    h2 x hx y hy ?_⟩
  rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj]
  exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hxy⟩

/-- CR 2.14 at `Δ = 9`, **equal colours**: nonadjacent `x`, `y` in `R` with at most nine neighbours
in `R` altogether get the same colour in some 8-colouring of `G[R]`.  `R` need not be proper, and
the paper's alternative (a 9-clique in the merged graph) does not occur. -/
theorem exists_eq (hG : ChildMinimal G) {R : Finset V} {x y : V} (hx : x ∈ R)
    (hy : y ∈ R) (hxy : x ≠ y) (nxy : ¬ G.Adj x y)
    (hn : (anchors G R x ∪ anchors G R y).card ≤ 9) :
    ∃ c : V → ℕ, (∀ v ∈ R, c v < 8) ∧ (∀ u ∈ R, ∀ v ∈ R, G.Adj u v → c u ≠ c v) ∧ c x = c y := by
  have h1 : R \ {x, y} ∪ {x, y} = R :=
    sdiff_union_of_subset (insert_subset hx (singleton_subset_iff.mpr hy))
  obtain ⟨c, hc, he⟩ := merge_pair hG (R := R \ {x, y}) (u := x) (v := y) (by simp) (by simp) hxy nxy
    ((card_le_card (by
      intro v hv
      obtain ⟨h2, s, hs, hsv⟩ := mem_nb.mp hv
      have h3 := (mem_sdiff.mp h2).1
      simp only [mem_insert, mem_singleton] at hs
      rcases hs with rfl | rfl
      · exact mem_union_left _ (mem_anchors.mpr ⟨h3, hsv⟩)
      · exact mem_union_right _ (mem_anchors.mpr ⟨h3, hsv⟩))).trans hn)
  rw [h1] at hc
  exact ⟨c, hc.1, hc.2, he⟩

/-- CR 2.15 at `Δ = 9`: one pair different and a disjoint nonadjacent pair equal, in the same
8-colouring of `G[R]`. -/
theorem exists_ne_eq (hG : ChildMinimal G) {R : Finset V} {x₁ y₁ x₂ y₂ : V}
    (hx₁ : x₁ ∈ R) (hy₁ : y₁ ∈ R) (hx₂ : x₂ ∈ R) (hy₂ : y₂ ∈ R) (h₁ : x₁ ≠ y₁) (h₂ : x₂ ≠ y₂)
    (hd : Disjoint ({x₁, y₁} : Finset V) {x₂, y₂}) (n₂ : ¬ G.Adj x₂ y₂)
    (dx : degIn G R x₁ ≤ 8) (dy : degIn G R y₁ ≤ 8)
    (hn : (anchors G R x₂ ∪ anchors G R y₂).card ≤ 9) :
    ∃ c : V → ℕ, (∀ v ∈ R, c v < 8) ∧ (∀ u ∈ R, ∀ v ∈ R, G.Adj u v → c u ≠ c v) ∧
      c x₁ ≠ c y₁ ∧ c x₂ = c y₂ := by
  classical
  obtain ⟨G₁, hG₁⟩ : ∃ G₁, G₁ = G ⊔ SimpleGraph.edge x₁ y₁ := ⟨_, rfl⟩
  have adj : ∀ a b, G₁.Adj a b ↔ G.Adj a b ∨ ((a = x₁ ∧ b = y₁ ∨ a = y₁ ∧ b = x₁) ∧ a ≠ b) := by
    intro a b; rw [hG₁, SimpleGraph.sup_adj, SimpleGraph.edge_adj]
  have hx : x₁ ∉ ({x₂, y₂} : Finset V) := Finset.disjoint_left.mp hd (by simp)
  have hy : y₁ ∉ ({x₂, y₂} : Finset V) := Finset.disjoint_left.mp hd (by simp)
  have old : ∀ s ∈ ({x₂, y₂} : Finset V), ∀ v, G₁.Adj s v → G.Adj s v := by
    intro s hs v h
    rcases (adj s v).mp h with h | ⟨⟨h, -⟩ | ⟨h, -⟩, -⟩
    · exact h
    · exact absurd (h ▸ hs) hx
    · exact absurd (h ▸ hs) hy
  have hsub : ({x₂, y₂} : Finset V) ⊆ R := insert_subset hx₂ (singleton_subset_iff.mpr hy₂)
  have hnb : ∀ w ∈ nb G₁ (R \ ({x₂, y₂} ∪ ∅)) {x₂, y₂}, w ∈ R ∧ w ∉ ({x₂, y₂} : Finset V) ∧
      (G.Adj x₂ w ∨ G.Adj y₂ w) := by
    intro w hw
    obtain ⟨h1, s, hs, hsw⟩ := mem_nb.mp hw
    rw [union_empty] at h1
    refine ⟨(mem_sdiff.mp h1).1, (mem_sdiff.mp h1).2, ?_⟩
    have h2 := old s hs w hsw
    simp only [mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact Or.inl h2
    · exact Or.inr h2
  obtain ⟨c, hc, hcS, -⟩ := merge hG G₁ (fun a b h => (adj a b).mpr (Or.inl h)) (R := R)
    (S := {x₂, y₂}) (T := ∅) hsub (empty_subset _) (disjoint_empty_right _)
    (fun a ha b hb h => indep_pair n₂ a ha b hb (old a ha b h)) indep_empty
    (Or.inr (by rw [card_pair h₂]))
    (by
      intro v _ _ _
      have h := edge_degIn (G := G) R x₁ y₁ v
      have h' := (degIn_le_degree R v).trans (hG.degree_le v)
      have h3 : degIn G₁ R v = degIn (G ⊔ SimpleGraph.edge x₁ y₁) R v := by subst hG₁; congr
      rw [h3]
      by_cases e : v = x₁ ∨ v = y₁
      · simp only [e, ite_true] at h
        rcases e with rfl | rfl <;> omega
      · simp only [e, ite_false] at h
        omega)
    (by
      rw [card_empty]
      refine (card_le_card fun w hw => ?_).trans hn
      obtain ⟨h1, -, h2 | h2⟩ := hnb w hw
      · exact mem_union_left _ (mem_anchors.mpr ⟨h1, h2⟩)
      · exact mem_union_right _ (mem_anchors.mpr ⟨h1, h2⟩))
    (by rw [nb_empty, card_empty, card_pair h₂]; omega)
    (fun K _ h h' => edge_no_K9 hG h₁ h (hG₁ ▸ h'))
    (by
      intro K hK h8 hcl
      have cov := fun w hw => (hnb w (hK hw)).2.2
      have hx₂K : x₂ ∉ K := fun h => (hnb x₂ (hK h)).2.1 (by simp)
      have hy₂K : y₂ ∉ K := fun h => (hnb y₂ (hK h)).2.1 (by simp)
      by_cases hboth : x₁ ∈ K ∧ y₁ ∈ K
      · -- six further vertices; one of `x₂`, `y₂` sees three of them
        obtain ⟨hxK, hyK⟩ := hboth
        obtain ⟨A, hA⟩ : ∃ A, A = (K.erase x₁).erase y₁ := ⟨_, rfl⟩
        have hA6 : A.card = 6 := by
          rw [hA, card_erase_of_mem (mem_erase.mpr ⟨h₁.symm, hyK⟩), card_erase_of_mem hxK, h8]
        have mA : ∀ a ∈ A, a ∈ K ∧ a ≠ x₁ ∧ a ≠ y₁ := by
          intro a ha
          rw [hA, mem_erase, mem_erase] at ha
          tauto
        have adjA : ∀ a ∈ A, ∀ b ∈ K, a ≠ b → G.Adj a b := by
          intro a ha b hb hab
          obtain ⟨h1, h2, h3⟩ := mA a ha
          have := (adj a b).mp (hcl a h1 b hb hab)
          tauto
        have key : ∀ u, u ∉ K → (anchors G A u).card ≤ 2 := by
          intro u hu
          by_contra h
          obtain ⟨T, hT, hT3⟩ := exists_subset_card_eq (show 3 ≤ (anchors G A u).card by omega)
          obtain ⟨p, q, r, pq, pr, qr, rfl⟩ := card_eq_three.mp hT3
          have hp := mem_anchors.mp (hT (show p ∈ _ by simp))
          have hq := mem_anchors.mp (hT (show q ∈ _ by simp))
          have hr := mem_anchors.mp (hT (show r ∈ _ by simp))
          have hpK := (mA p hp.1).1
          have hqK := (mA q hq.1).1
          have hrK := (mA r hr.1).1
          have hsubK : ({p, q, r} : Finset V) ⊆ K := by
            intro t ht
            simp only [mem_insert, mem_singleton] at ht
            rcases ht with rfl | rfl | rfl <;> assumption
          have h6 := hG.noSix p q r (adjA p hp.1 q hqK pq) (adjA p hp.1 r hrK pr)
            (adjA q hq.1 r hrK qr) (insert u (K \ {p, q, r})) (by
              intro s hs
              rcases mem_insert.mp hs with rfl | hs
              · exact ⟨hp.2, hq.2, hr.2⟩
              · obtain ⟨s1, s2⟩ := mem_sdiff.mp hs
                simp only [mem_insert, mem_singleton, not_or] at s2
                exact ⟨(adjA p hp.1 s s1 (Ne.symm s2.1)).symm,
                  (adjA q hq.1 s s1 (Ne.symm s2.2.1)).symm,
                  (adjA r hr.1 s s1 (Ne.symm s2.2.2)).symm⟩)
          rw [card_insert_of_notMem fun h => hu (mem_sdiff.mp h).1, card_sdiff_of_subset hsubK, h8,
            hT3] at h6
          omega
        have k1 := key x₂ hx₂K
        have k2 := key y₂ hy₂K
        have k3 : A ⊆ anchors G A x₂ ∪ anchors G A y₂ := by
          intro a ha
          rcases cov a (mA a ha).1 with h | h
          · exact mem_union_left _ (mem_anchors.mpr ⟨ha, h⟩)
          · exact mem_union_right _ (mem_anchors.mpr ⟨ha, h⟩)
        have k4 := (card_le_card k3).trans (card_union_le _ _)
        omega
      · refine no_cover hG h8 ?_ hx₂K hy₂K cov
        intro a ha b hb hab
        rcases (adj a b).mp (hcl a ha b hb hab) with h | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩
        · exact h
        · exact absurd ⟨ha, hb⟩ hboth
        · exact absurd ⟨hb, ha⟩ hboth)
    (by intro K hK h _; rw [nb_empty, subset_empty] at hK; rw [hK, card_empty] at h; omega)
    (by intro K _ hK h _; rw [nb_empty, subset_empty] at hK; rw [hK, card_empty] at h; omega)
  exact ⟨c, hc.1, fun u hu v hv huv => hc.2 u hu v hv ((adj u v).mpr (Or.inl huv)),
    hc.2 x₁ hx₁ y₁ hy₁ ((adj _ _).mpr (Or.inr ⟨Or.inl ⟨rfl, rfl⟩, h₁⟩)),
    hcS x₂ (by simp) y₂ (by simp)⟩

/-- CR 2.7 at `Δ = 9`.  Let `F ≠ ∅` and let `C` be the vertices of `F` with at most one neighbour
outside `F`.  Either some 8-colouring of `G - F` leaves two vertices of `C` different lists, or some
8-colouring leaves a vertex of `C` all eight colours, or `C` has a common neighbour outside `F`
(or `C` is empty, which the paper does not mention). -/
theorem different_lists (hG : ChildMinimal G) {F : Finset V} (hF : F.Nonempty) :
    (∃ c : V → ℕ, (∀ v ∈ univ \ F, c v < 8) ∧
      (∀ u ∈ univ \ F, ∀ v ∈ univ \ F, G.Adj u v → c u ≠ c v) ∧
      ∃ x ∈ F, ∃ y ∈ F, degIn G (univ \ F) x ≤ 1 ∧ degIn G (univ \ F) y ≤ 1 ∧
        range 8 \ (anchors G (univ \ F) x).image c ≠ range 8 \ (anchors G (univ \ F) y).image c) ∨
    (∃ c : V → ℕ, (∀ v ∈ univ \ F, c v < 8) ∧
      (∀ u ∈ univ \ F, ∀ v ∈ univ \ F, G.Adj u v → c u ≠ c v) ∧
      ∃ x ∈ F, degIn G (univ \ F) x ≤ 1 ∧
        (range 8 \ (anchors G (univ \ F) x).image c).card = 8) ∨
    (∃ z ∉ F, ∀ x ∈ F, degIn G (univ \ F) x ≤ 1 → G.Adj z x) ∨
    ∀ x ∈ F, ¬ degIn G (univ \ F) x ≤ 1 := by
  have hR : univ \ F ≠ univ := by
    intro h
    obtain ⟨q, hq⟩ := hF
    have : q ∈ univ \ F := by rw [h]; exact mem_univ q
    exact (mem_sdiff.mp this).2 hq
  by_cases h0 : ∃ x ∈ F, degIn G (univ \ F) x = 0
  · obtain ⟨x, hx, hx0⟩ := h0
    obtain ⟨c, h1, h2⟩ := hG.colOn hR
    refine Or.inr (Or.inl ⟨c, h1, h2, x, hx, by omega, ?_⟩)
    rw [card_eq_zero.mp hx0, image_empty, sdiff_empty, card_range]
  push Not at h0
  by_cases hC : ∀ x ∈ F, ¬ degIn G (univ \ F) x ≤ 1
  · exact Or.inr (Or.inr (Or.inr hC))
  push Not at hC
  obtain ⟨x, hx, hx1⟩ := hC
  have one : ∀ u ∈ F, degIn G (univ \ F) u ≤ 1 → ∃ z, anchors G (univ \ F) u = {z} :=
    fun u hu h => card_eq_one.mp (le_antisymm h (Nat.one_le_iff_ne_zero.mpr (h0 u hu)))
  obtain ⟨z, hz⟩ := one x hx hx1
  have hz' := mem_anchors.mp (by rw [hz]; exact mem_singleton_self z : z ∈ anchors G (univ \ F) x)
  by_cases hall : ∀ y ∈ F, degIn G (univ \ F) y ≤ 1 → G.Adj z y
  · exact Or.inr (Or.inr (Or.inl ⟨z, (mem_sdiff.mp hz'.1).2, hall⟩))
  push Not at hall
  obtain ⟨y, hy, hy1, hzy⟩ := hall
  obtain ⟨w, hw⟩ := one y hy hy1
  have hw' := mem_anchors.mp (by rw [hw]; exact mem_singleton_self w : w ∈ anchors G (univ \ F) y)
  have hne : z ≠ w := fun e => hzy (e ▸ hw'.2.symm)
  have low : ∀ a u, u ∈ F → G.Adj u a → degIn G (univ \ F) a ≤ 8 := by
    intro a u hu hua
    have h1 := deg_compl hG F a
    have h2 : 0 < degIn G F a := degIn_pos_iff.mpr ⟨u, hu, hua.symm⟩
    omega
  obtain ⟨c, h1, h2, h3⟩ := hG.exists_ne hR hz'.1 hw'.1 hne (low z x hx hz'.2) (low w y hy hw'.2)
  refine Or.inl ⟨c, h1, h2, x, hx, y, hy, hx1, hy1, fun he => ?_⟩
  rw [hz, hw, image_singleton, image_singleton] at he
  have h4 : c w ∈ range 8 \ {c z} :=
    mem_sdiff.mpr ⟨mem_range.mpr (h1 w hw'.1), by simp [h3.symm]⟩
  rw [he] at h4
  exact (mem_sdiff.mp h4).2 (mem_singleton_self _)

end ChildMinimal

/-! ## The same statements for mules -/

namespace Mule

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Cranston–Rabern, Lemma 2.16** at `Δ = 9`: no triangle of a mule has six common
neighbours. -/
theorem noSix (hG : Mule G) : NoSix G := hG.childMinimal.noSix

/-- **Cranston–Rabern, Corollary 2.11** at `Δ = 9`. -/
theorem degIn_eight_le_one (hG : Mule G) :
    ∀ K : Finset V, G.IsNClique 8 K → ∀ v ∉ K, degIn G K v ≤ 1 :=
  hG.childMinimal.degIn_eight_le_one

theorem eight_disjoint (hG : Mule G) {K L : Finset V} (hK : G.IsNClique 8 K)
    (hL : G.IsNClique 8 L) (hne : K ≠ L) : Disjoint K L :=
  hG.childMinimal.eight_disjoint hK hL hne

/-- Cranston–Rabern, Lemma 2.6 at `Δ = 9`. -/
theorem exists_ne (hG : Mule G) {R : Finset V} (hR : R ≠ univ) {x y : V} (hx : x ∈ R)
    (hy : y ∈ R) (hxy : x ≠ y) (dx : degIn G R x ≤ 8) (dy : degIn G R y ≤ 8) :
    ∃ c : V → ℕ, (∀ v ∈ R, c v < 8) ∧ (∀ u ∈ R, ∀ v ∈ R, G.Adj u v → c u ≠ c v) ∧ c x ≠ c y :=
  hG.childMinimal.exists_ne hR hx hy hxy dx dy

/-- Cranston–Rabern, Lemma 2.14 at `Δ = 9`. -/
theorem exists_eq (hG : Mule G) {R : Finset V} {x y : V} (hx : x ∈ R)
    (hy : y ∈ R) (hxy : x ≠ y) (nxy : ¬ G.Adj x y)
    (hn : (anchors G R x ∪ anchors G R y).card ≤ 9) :
    ∃ c : V → ℕ, (∀ v ∈ R, c v < 8) ∧ (∀ u ∈ R, ∀ v ∈ R, G.Adj u v → c u ≠ c v) ∧ c x = c y :=
  hG.childMinimal.exists_eq hx hy hxy nxy hn

/-- **The vertices of degree 8 form a clique.**  This is the one statement here that uses the
maximal number of edges. -/
theorem low_adj (hG : Mule G) {x y : V} (hx : G.degree x = 8) (hy : G.degree y = 8) (hxy : x ≠ y) :
    G.Adj x y := by
  classical
  by_contra nxy
  have hC : Counterexample (G ⊔ SimpleGraph.edge x y) := by
    refine ⟨fun v => ?_, fun K hK => ?_, fun h => ?_⟩
    · rw [← degIn_univ]
      have h := edge_degIn (G := G) univ x y v
      rw [degIn_univ (G := G)] at h
      have h' := hG.degree_le v
      by_cases e : v = x ∨ v = y
      · simp only [e, ite_true] at h
        rcases e with rfl | rfl <;> omega
      · simp only [e, ite_false] at h
        omega
    · exact edge_no_K9 hG.childMinimal hxy hK.card_eq fun a ha b hb hab => hK.isClique ha hb hab
    · exact hG.not_colorable (h.mono_left le_sup_left)
  have h1 := hG.most _ hC
  refine absurd h1 (not_le.mpr (Nat.lt_of_succ_le (le_of_eq ?_)))
  convert (G.card_edgeFinset_sup_edge nxy hxy).symm

end Mule

end BK9

end
