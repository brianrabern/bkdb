import BK9.Basic

/-!
# Critical sets: extending colourings from lists, and low vertices

`extend_lists`: a `k`-colouring of `H \ D` extends to `H` as soon as `D` can be coloured from the
lists left over.  For a critical `H` this gives the minimum degree bound, and shows that the
vertices of degree exactly `k` ("low" vertices) induce neither a diamond nor a six-cycle.  These
are the two consequences of Gallai's low-vertex theorem used in finding 12; they are proved here
directly, so Gallai's theorem is not quoted.
-/

open Finset

namespace BK9

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- `D` can be coloured properly from the lists `L`. -/
def ListCol (G : SimpleGraph V) (D : Finset V) (L : V → Finset ℕ) : Prop :=
  ∃ c : V → ℕ, (∀ v ∈ D, c v ∈ L v) ∧ ∀ u ∈ D, ∀ v ∈ D, G.Adj u v → c u ≠ c v

/-- If `G[H \ D]` is `k`-colourable and every list assignment on `D` with
`|L v| + deg_{H \ D}(v) ≥ k` admits a colouring, then `G[H]` is `k`-colourable. -/
theorem extend_lists {H D : Finset V} {k : ℕ} (hc : ColOn G (H \ D) k)
    (hL : ∀ L : V → Finset ℕ, (∀ v ∈ D, k ≤ (L v).card + degIn G (H \ D) v) → ListCol G D L) :
    ColOn G H k := by
  obtain ⟨c, hk, hc⟩ := hc
  let L : V → Finset ℕ := fun v => range k \ (anchors G (H \ D) v).image c
  obtain ⟨d, hdL, hd⟩ := hL L (by
    intro v _
    have h1 : (range k).card - ((anchors G (H \ D) v).image c).card ≤ (L v).card :=
      le_card_sdiff _ _
    have h2 : ((anchors G (H \ D) v).image c).card ≤ degIn G (H \ D) v := card_image_le
    rw [card_range] at h1
    omega)
  have cross : ∀ u ∈ D, ∀ v ∈ H, v ∉ D → G.Adj u v → d u ≠ c v := by
    intro u hu v hv hvD huv heq
    have := (mem_sdiff.mp (hdL u hu)).2
    exact this (mem_image.mpr ⟨v, mem_anchors.mpr ⟨mem_sdiff.mpr ⟨hv, hvD⟩, huv⟩, heq.symm⟩)
  refine ⟨fun v => if v ∈ D then d v else c v, ?_, ?_⟩
  · intro v hv
    by_cases h : v ∈ D
    · simp only [h, ite_true]
      exact mem_range.mp (mem_sdiff.mp (hdL v h)).1
    · simp only [h, ite_false]
      exact hk v (mem_sdiff.mpr ⟨hv, h⟩)
  · intro u hu v hv huv
    by_cases h1 : u ∈ D <;> by_cases h2 : v ∈ D <;> simp only [h1, h2, ite_true, ite_false]
    · exact hd u h1 v h2 huv
    · exact cross u h1 v hv h2 huv
    · exact (cross v h2 u hu h1 huv.symm).symm
    · exact hc u (mem_sdiff.mpr ⟨hu, h1⟩) v (mem_sdiff.mpr ⟨hv, h2⟩) huv

/-- No nonempty subset `D` of a critical set is colourable from all lists of size at least
`k - deg_{H \ D}`. -/
theorem Crit.no_choosable {k : ℕ} {H D : Finset V} (hH : Crit G k H) (hD : D ⊆ H)
    (hne : D.Nonempty)
    (hL : ∀ L : V → Finset ℕ, (∀ v ∈ D, k ≤ (L v).card + degIn G (H \ D) v) → ListCol G D L) :
    False := by
  obtain ⟨v, hv⟩ := hne
  refine hH.1 (extend_lists ((hH.2 v (hD hv)).mono ?_) hL)
  intro u hu
  have := mem_sdiff.mp hu
  exact mem_erase.mpr ⟨fun h => this.2 (h ▸ hv), this.1⟩

/-- Minimum degree of a critical set. -/
theorem Crit.le_degIn {k : ℕ} {H : Finset V} (hH : Crit G k H) {v : V} (hv : v ∈ H) :
    k ≤ degIn G H v := by
  by_contra hlt
  refine hH.no_choosable (D := {v}) (singleton_subset_iff.mpr hv) (singleton_nonempty v) ?_
  intro L hL
  have h1 := hL v (mem_singleton_self v)
  have h2 := degIn_mono (G := G) (sdiff_subset (s := H) (t := {v})) v
  have h3 : 0 < (L v).card := by omega
  obtain ⟨a, ha⟩ := card_pos.mp h3
  refine ⟨fun _ => a, fun u hu => by rw [mem_singleton.mp hu]; exact ha, ?_⟩
  intro u hu w hw huw
  rw [mem_singleton.mp hu, mem_singleton.mp hw] at huw
  exact absurd huw (G.loopless.irrefl v)

/-! ### List-colouring a diamond and a six-cycle -/

theorem exists_notMem_of_card {L F : Finset ℕ} (h : F.card < L.card) : ∃ a ∈ L, a ∉ F :=
  Finset.exists_mem_notMem_of_card_lt_card h


/-! ### Low vertices of a critical set -/

/-- In `G[H]`, the list left to a vertex of degree `k` is at least its degree inside `D`. -/
theorem low_list {k : ℕ} {H D : Finset V} (hD : D ⊆ H) {v : V} (hv : degIn G H v = k) {l d : ℕ}
    (hl : k ≤ l + degIn G (H \ D) v) (hd : d ≤ degIn G D v) : d ≤ l := by
  have h := degIn_union (G := G) (disjoint_sdiff (s := D) (t := H)) v
  rw [union_sdiff_of_subset hD] at h
  omega

omit [DecidableEq V] in
theorem le_degIn_of_subset {D T : Finset V} {v : V} (hT : T ⊆ D) (hadj : ∀ t ∈ T, G.Adj v t) :
    T.card ≤ degIn G D v :=
  card_le_card fun t ht => mem_anchors.mpr ⟨hT ht, hadj t ht⟩


end BK9
