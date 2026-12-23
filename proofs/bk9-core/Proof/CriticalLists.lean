import CriticalWitness

/-! # A353 v2 III §4 and X §1. Lists at connected sets of low vertices -/

namespace BK9.V3
open Finset SimpleGraph GallaiForest

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S D : Finset V} {c : V → ℕ}

/-- A specified four-colouring of the part already coloured. -/
structure FourOn (G : SimpleGraph V) (A : Finset V) (c : V → ℕ) : Prop where
  bound : ∀ v ∈ A, c v < 4
  valid : ∀ u ∈ A, ∀ v ∈ A, G.Adj u v → c u ≠ c v

/-- The residual four-colour list at v when the exterior of D is coloured. -/
abbrev residual (G : SimpleGraph V) [DecidableRel G.Adj] (S D : Finset V) (c : V → ℕ) :=
  left G S D (fun _ => range 4) c

theorem residual_degree (low : D ⊆ lowPart G 4 S) (c : V → ℕ) :
    ∀ v ∈ D, degIn G D v ≤ (residual G S D c v).card := by
  intro v hv
  apply card_left (low.trans (filter_subset ..)) c
  exact (mem_filter.mp (low hv)).2.le.trans (card_range _).ge

/-- A specified exterior colouring extends if every vertex of D can reach
some vertex with list surplus. The surplus vertices may vary by component. -/
theorem FourOn.extend_surplus (hc : FourOn G (S \ D) c) (low : D ⊆ lowPart G 4 S)
    (extra : ∀ v ∈ D, ∃ u ∈ D,
      degIn G D u < (residual G S D c u).card ∧ Reach G D v u) : ColOn G S 4 := by
  have finish := listCol_of_reach_surplus D _ (residual_degree low c) extra
  obtain ⟨d, bound, proper⟩ := glue (fun v hv => mem_range.mpr (hc.bound v hv)) hc.valid finish
  exact ⟨d, fun v hv => mem_range.mp (bound _ hv), proper⟩

/-- Two exterior neighbours with the same colour give a strict surplus. -/
theorem residual_surplus (low : D ⊆ lowPart G 4 S) {u : V} (hu : u ∈ D)
    (repeat_colour : ¬ Set.InjOn c ↑(anchors G (S \ D) u)) :
    degIn G D u < (residual G S D c u).card := by
  have sub : D ⊆ S := low.trans (filter_subset ..)
  have deg := degIn_union (G := G) (disjoint_sdiff (s := D) (t := S)) u
  rw [union_sdiff_of_subset sub, (mem_filter.mp (low hu)).2] at deg
  have lt : ((anchors G (S \ D) u).image c).card < degIn G (S \ D) u :=
    lt_of_le_of_ne card_image_le (fun eq => repeat_colour (card_image_iff.mp eq))
  have le : (range 4).card - ((anchors G (S \ D) u).image c).card ≤
      (residual G S D c u).card := le_card_sdiff ..
  rw [card_range] at le
  omega

theorem FourOn.extend_repeats (hc : FourOn G (S \ D) c) (low : D ⊆ lowPart G 4 S)
    (repeats : ∀ v ∈ D, ∃ u ∈ D, (¬ Set.InjOn c ↑(anchors G (S \ D) u)) ∧ Reach G D v u) :
    ColOn G S 4 := by
  apply hc.extend_surplus low
  intro v hv
  obtain ⟨u, hu, rep, path⟩ := repeats v hv
  exact ⟨u, hu, residual_surplus low hu rep, path⟩

namespace CriticalOn

theorem no_repetition (h : CriticalOn G S) (low : D ⊆ lowPart G 4 S)
    (conn : ConnOn G D) (hc : FourOn G (S \ D) c) {u : V} (hu : u ∈ D) :
    Set.InjOn c ↑(anchors G (S \ D) u) := by
  by_contra rep
  exact h.bad (hc.extend_repeats low fun v hv => ⟨u, hu, rep, conn v hv u hu⟩)

/-- A two-connected set of lows has exactly one common residual list, with
cardinality equal to its internal degree at every vertex. -/
theorem common_list (h : CriticalOn G S) (low : D ⊆ lowPart G 4 S)
    (conn : TwoConnOn G D) (ne : D.Nonempty) (hc : FourOn G (S \ D) c) :
    ∃ W, ∀ v ∈ D, residual G S D c v = W ∧ degIn G D v = W.card := by
  apply lists_equal conn ne (residual_degree low c)
  intro finish
  obtain ⟨d, bound, proper⟩ := glue (fun v hv => mem_range.mpr (hc.bound v hv)) hc.valid finish
  exact h.bad ⟨d, fun v hv => mem_range.mp (bound _ hv), proper⟩

/-- Three distinct colours at contacts of a low cycle exclude a witness. -/
theorem cycle_contacts (h : CriticalOn G S) (low : D ⊆ lowPart G 4 S)
    (conn : TwoConnOn G D) (ne : D.Nonempty) (cycle : ∀ v ∈ D, degIn G D v = 2)
    (hc : FourOn G (S \ D) c) :
    ∃ C : Finset ℕ, C.card = 2 ∧ ∀ v ∈ D, (anchors G (S \ D) v).image c = C := by
  obtain ⟨W, common⟩ := h.common_list low conn ne hc
  have sub (v : V) : (anchors G (S \ D) v).image c ⊆ range 4 := by
    exact image_subset_iff.mpr fun u hu => mem_range.mpr (hc.bound u (mem_anchors.mp hu).1)
  have exact_set (v) (hv : v ∈ D) : (anchors G (S \ D) v).image c = range 4 \ W := by
    rw [← (common v hv).1]
    exact (Finset.sdiff_sdiff_eq_self (sub v)).symm
  refine ⟨_, ?_, exact_set⟩
  obtain ⟨v, hv⟩ := ne
  rw [← exact_set v hv, card_image_of_injOn (h.no_repetition low conn.1 hc hv)]
  have deg := degIn_union (G := G) (disjoint_sdiff (s := D) (t := S)) v
  rw [union_sdiff_of_subset (low.trans (filter_subset ..)),
    (mem_filter.mp (low hv)).2, cycle v hv] at deg
  change degIn G (S \ D) v = 2
  omega

end CriticalOn
end BK9.V3

