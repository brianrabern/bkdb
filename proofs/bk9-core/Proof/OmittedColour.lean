import OmittedTriangle

/-! # X §4. Excluding the omitted edge -/

namespace BK9.V3.Static.Omitted
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] [Finite V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S X : Finset V} {P : Finset (Finset V)} {x y : V}

theorem impossible (m : Omitted G S P X x y) : False := by
  classical
  let R := {C // Component G (lowPart G 4 S) C}
  let := Fintype.ofFinite R
  let rows (r : R) := r.val \ {x,y}
  let M := univ.filter fun r : R => (rows r).card < 3
  let d (r : R) := if r ∈ M then 2 else 3
  have inside (r) : rows r ⊆ ungrouped S P := fun _ h =>
    m.free (r.property.sub (mem_sdiff.mp h).1) (mem_sdiff.mp h).2
  have dis : Pairwise fun i j => Disjoint (rows i) (rows j) := fun i j ne =>
    (i.property.disjoint j.property (fun eq => ne (Subtype.ext eq))).mono
      sdiff_subset sdiff_subset
  have count : M.card ≤ 2 := by
    let hit (r : R) := r.val ∩ {x,y}
    have pair : Set.PairwiseDisjoint (↑M : Set R) hit :=
      fun i _ j _ ne => (i.property.disjoint j.property (fun eq => ne (Subtype.ext eq))).mono
        inter_subset_left inter_subset_left
    have sub : M.biUnion hit ⊆ {x,y} := biUnion_subset_iff_forall_subset.mpr
      (fun _ _ => inter_subset_right)
    have one (r) (hr : r ∈ M) : (hit r).card = 1 :=
      (m.marked_size r.property (mem_filter.mp hr).2).2
    have le := card_le_card sub
    rwa [card_biUnion pair,sum_const_nat one,mul_one,card_pair m.ne] at le
  have supply (r) : 2 * d r ≤ crossing G (highs G S) (rows r) := by
    have two (v) (hv : v ∈ rows r) : degIn G (highs G S) v = 2 :=
      m.two (r.property.sub (mem_sdiff.mp hv).1)
    rw [crossing,sum_const_nat two,mul_comm]
    apply Nat.mul_le_mul_right
    unfold d
    split
    · rename_i h
      exact (m.marked_size r.property (mem_filter.mp h).2).1.ge
    rename_i h
    exact le_of_not_gt (fun k => h (mem_filter.mpr ⟨mem_univ _,k⟩))
  obtain ⟨B,ok,db⟩ := select_contacts d inside dis m.ext_cap supply
  have small (r) : (B r).card ≤ 3 := by rw [(ok r).1];unfold d;split <;> decide
  have mark (r) (hr : r ∈ M) : (B r).card = 2 := (ok r).1.trans (ite_eq_left hr)
  have off (r) (hr : r ∈ M) (v) (hv : v ∈ B r) : v ∉ X :=
    m.small_off r.property (mem_filter.mp hr).2 ((ok r).2 hv)
  obtain ⟨c,col,inj,served⟩ := m.marked B M count mark off small
    (fun r => (ok r).2.trans (filter_subset ..)) db
  apply m.critical.bad
  apply extend_cycles Subset.rfl m.regular (m.colour_high (col.restrict
    (fun _ h => m.high_position h)))
  intro C p
  rw [m.outside]
  let r : R := ⟨C,p⟩
  by_cases hr : r ∈ M
  · obtain ⟨v,hv,k⟩ := served r hr
    exact m.marked_triple p col (mem_filter.mp hr).2 ((ok r).2 hv) k
  have sub : B r ⊆ touching G (highs G S) C := by
    intro v hv
    obtain ⟨hi,z,hz,e⟩ := mem_touching.mp ((ok r).2 hv)
    exact mem_touching.mpr ⟨hi,z,(mem_sdiff.mp hz).1,e⟩
  have le := card_le_card (image_subset_image (f := c) sub)
  rwa [card_image_of_injOn (inj r hr),(ok r).1,show d r = 3 from ite_eq_right hr] at le

end BK9.V3.Static.Omitted
