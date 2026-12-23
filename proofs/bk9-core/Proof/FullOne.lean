import MixedLists

/-! # X §2. At most one exceptional component with full high fours -/

namespace BK9.V3.Static.Full
open Finset SimpleGraph GallaiForest
variable {V : Type*} [DecidableEq V] [Finite V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S C A B X Q : Finset V} {P : Finset (Finset V)} {u v : V}
variable (m : Full G S P) (pot : potential G S ≤ 1)
include m pot

theorem exceptional : ∃ C, Component G (lowPart G 4 S) C ∧
    ∀ D, Component G (lowPart G 4 S) D → D ≠ C → ∀ v ∈ D, degIn G D v = 2 := by
  have two : weight G S P S ≤ 2 := by have := m.total_charge;omega
  by_cases pos : ∃ C, Component G (lowPart G 4 S) C ∧ weight G S P C ≠ 0
  · obtain ⟨C,p,k⟩ := pos
    refine ⟨C,p,?_⟩
    intro D d ne
    apply (m.of_component d).regular_iff.mpr
    have le := (weight_mono (union_subset (m.of_component d).sub
      (m.of_component p).sub)).trans two
    rw [weight_union (d.disjoint p ne)] at le
    have := (m.of_component p).even
    omega
  have ne : (lowPart G 4 S).Nonempty := by
    have := m.difference
    have := m.bounds
    have := m.order
    have := m.order_split
    exact card_pos.mp (by omega)
  obtain ⟨v,hv⟩ := ne
  obtain ⟨C,p,_⟩ := component_exists G hv
  exact ⟨C,p,fun D d _ => (m.of_component d).regular_iff.mpr
    (by_contra fun no => pos ⟨D,d,no⟩)⟩

omit [Finite V] in
theorem cheap (p : Component G (lowPart G 4 S) C) :
    ∃ v ∈ C, degIn G (highs G S) v = 2 := by
  by_contra! no
  have pos (v) (hv : v ∈ C) : 1 ≤ charge G S P v := by
    have eq := m.low_charge (p.sub hv)
    rw [ungrouped_receipts ((m.of_component p).free hv)] at eq
    have := no v hv
    omega
  have le : C.card ≤ weight G S P C := by simpa [weight] using sum_le_sum pos
  have := (m.of_component p).size
  have := weight_mono (G := G) (S := S) (P := P) (m.of_component p).sub
  have := m.total_charge
  omega

theorem impossible_one : False := by
  classical
  obtain ⟨C,p,reg⟩ := m.exceptional pot
  obtain ⟨u,hu,two⟩ := m.cheap pot p
  obtain ⟨x,y,ne,eq⟩ := card_eq_two.mp two
  have hx : x ∈ anchors G (highs G S) u := by simp [eq]
  have hy : y ∈ anchors G (highs G S) u := by simp [eq]
  have xh := (mem_anchors.mp hx).1
  have yh := (mem_anchors.mp hy).1
  have apart : group P x ≠ group P y := fun h =>
    ne (m.different ((m.of_component p).free hu) hx hy h)
  let R := {D // Component G (lowPart G 4 S) D ∧ D ≠ C}
  let rows (r : R) := r.val
  let L := (lowPart G 4 S).erase u
  have inside (r : R) : rows r ⊆ L := by
    intro v hv
    have miss := disjoint_right.mp (r.property.1.disjoint p r.property.2) hu
    exact mem_erase.mpr ⟨fun e => miss (e ▸ hv),r.property.1.sub hv⟩
  have dis : Pairwise fun i j => Disjoint (rows i) (rows j) :=
    fun i j ne => i.property.1.disjoint j.property.1 (fun eq => ne (Subtype.ext eq))
  have cap (z) (hz : z ∈ highs G S) : degIn G (lowPart G 4 S) z ≤ 2 :=
    m.free.symm ▸ m.position_cap z (m.high_position hz)
  have cap' (z) (hz : z ∈ highs G S) : degIn G L z ≤ 2 :=
    (degIn_mono (erase_subset ..) z).trans (cap z hz)
  have one : degIn G L y ≤ 1 := by
    have lt : degIn G L y < degIn G (lowPart G 4 S) y :=
      degIn_erase_lt (p.sub hu) (mem_anchors.mp hy).2.symm
    have := cap y yh
    omega
  have supply (r : R) : 6 ≤ crossing G (highs G S) (rows r) := by
    rw [← m.outside]
    exact r.property.1.supply Subset.rfl (reg _ r.property.1 r.property.2)
  obtain ⟨c,b,ok,same,many⟩ := equal_triples (group P)
    (m.edge_degree (fun _ h => m.high_position h)) inside dis cap' supply xh yh apart one
  apply m.critical.bad
  apply extend_mixed Subset.rfl (m.colour_high (c := c) ⟨b,ok⟩)
  intro D d
  by_cases e : D = C
  · subst D
    refine .inl ⟨u,hu,row_repeats Subset.rfl two (a := c y) ?_⟩
    intro z hz
    rw [eq,mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact same
    · rfl
  refine .inr ⟨reg D d e,?_⟩
  rw [m.outside]
  exact many ⟨D,d,e⟩

omit pot in
theorem impossible : False := by
  by_cases two : potential G S = 2
  · exact m.impossible_two two
  have := m.bounds
  exact m.impossible_one (by omega)

end BK9.V3.Static.Full
