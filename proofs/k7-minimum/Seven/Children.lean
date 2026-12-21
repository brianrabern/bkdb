import BK9

/-! # Global minimality and colourings of smaller graphs

We need to identify two disjoint pairs in a proper induced subgraph. The resulting
graph need only satisfy the degree and nine-clique bounds. -/
open Finset
namespace BK9

/-- Borodin–Kostochka at `Δ = 9`: maximum degree at most 9 and no `K₉` give an 8-colouring. -/
def Statement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v ≤ 9) → G.CliqueFree 9 → G.Colorable 8

/-- `G` refutes `Statement`. -/
structure Counterexample {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Prop where
  degree_le : ∀ v, G.degree v ≤ 9
  cliqueFree : G.CliqueFree 9
  not_colorable : ¬ G.Colorable 8

def Indep {V : Type*} (G : SimpleGraph V) (J : Finset V) : Prop :=
  ∀ a ∈ J, ∀ b ∈ J, ¬ G.Adj a b

section Induce

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] in
theorem degree_induce_eq_degIn (R : Finset V) (v : (↑R : Set V)) [Fintype (↑R : Set V)]
    [DecidableRel (G.induce (↑R : Set V)).Adj] :
    (G.induce (↑R : Set V)).degree v = degIn G R v.1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, degIn,
    ← card_map (Function.Embedding.subtype _)]
  congr 1
  ext u
  simp only [mem_map, SimpleGraph.mem_neighborFinset, SimpleGraph.comap_adj,
    Function.Embedding.subtype_apply, mem_anchors, Subtype.exists, mem_coe]
  constructor
  · rintro ⟨x, hx, hadj, rfl⟩; exact ⟨hx, hadj⟩
  · rintro ⟨hx, hadj⟩; exact ⟨u, hx, hadj, rfl⟩

end Induce

/-- Every smaller image of an induced subgraph satisfying the two bounds is colourable. -/
structure ChildMinimal {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop extends Counterexample G where
  child : ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj] (f : V → V) (R : Finset V),
    R.image f ≠ univ → (∀ u ∈ R, ∀ v ∈ R, G.Adj u v → G'.Adj (f u) (f v)) →
    (∀ v ∈ R.image f, degIn G' (R.image f) v ≤ 9) →
    (∀ K ⊆ R.image f, ¬ G'.IsNClique 9 K) → ColOn G' (R.image f) 8

section Sources

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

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

namespace Extension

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

end Extension

namespace MergeFacts

open Extension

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

theorem deg_compl (hG : ChildMinimal G) (C : Finset V) (v : V) :
    degIn G (univ \ C) v + degIn G C v ≤ 9 := by
  have h := degIn_union (G := G) (sdiff_disjoint (s := C) (t := univ)) v
  rw [sdiff_union_of_subset (subset_univ C), degIn_univ] at h
  have := hG.degree_le v
  omega

omit [Fintype V] in
theorem nb_pair_le {X : Finset V} {x y : V} :
    (nb G X {x, y}).card ≤ degIn G X x + degIn G X y := by
  have : nb G X {x, y} = anchors G X x ∪ anchors G X y := by
    ext v; simp [mem_nb, mem_anchors, and_or_left]
  rw [this]; exact card_union_le _ _

omit [Fintype V] [DecidableRel G.Adj] in
theorem indep_pair {x y : V} (h : ¬ G.Adj x y) : Indep G {x, y} := by
  intro a ha b hb hab
  simp only [mem_insert, mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact G.loopless.irrefl _ hab
  · exact h hab
  · exact h hab.symm
  · exact G.loopless.irrefl _ hab

end MergeFacts
end BK9
