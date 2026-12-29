import MixedSlots

/-! # Colour the congested part first

Every nonempty set must meet more requests than it has places, if a
critical obstruction can be removed by one comparison per request.
We may keep any colouring on the complement of the set chosen by Hall.
-/
namespace ThreeEdges.Slots
open Finset SimpleGraph BK9 BK9.V3
open scoped Classical
variable {V E : Type} [DecidableEq V] [Fintype E]
  {P : E → Finset V} {H X : Finset V}

noncomputable def touched (P : E → Finset V) (X : Finset V) : Finset E :=
  univ.filter fun e => ∃ v ∈ X, v ∈ P e

theorem touches {e : E} : e ∈ touched P X ↔ ∃ v ∈ X, v ∈ P e := by
  simp [touched]

/-- A sparse set need not itself admit a matching. A nonempty
subset of it always does, even counting requests crossing its boundary. -/
theorem peel (pos : X.Nonempty) (few : (touched P X).card ≤ 2 * X.card) :
    ∃ Y ⊆ X, Y.Nonempty ∧ ∃ f : ↥(touched P Y) → V × Bool,
      Function.Injective f ∧ ∀ e, (f e).1 ∈ P e.val ∩ Y := by
  classical
  let cost (A : Finset V) := ((touched P A).card : ℤ) - 2 * A.card
  obtain ⟨Y,a,best⟩ := exists_min_image (X.powerset.filter Finset.Nonempty) cost
    ⟨X,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,pos⟩⟩
  obtain ⟨s,b⟩ := mem_filter.mp a
  have sub := mem_powerset.mp s
  have good (Z : Finset V) (h : Z ⊆ Y) : cost Y ≤ cost Z := by
    by_cases z : Z.Nonempty
    · exact best _ (mem_filter.mpr ⟨mem_powerset.mpr (h.trans sub),z⟩)
    have k := best X (mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,pos⟩)
    rw [not_nonempty_iff_eq_empty.mp z]
    unfold cost at *
    rw [card_empty]
    omega
  let M (e : ↥(touched P Y)) := places (P e.val ∩ Y)
  have hall (A : Finset ↥(touched P Y)) : A.card ≤ (A.biUnion M).card := by
    let Z := A.biUnion fun e => P e.val ∩ Y
    have u : Z ⊆ Y := biUnion_subset.mpr fun _ _ => inter_subset_right
    have inc : A.image Subtype.val ∪ touched P (Y \ Z) ⊆ touched P Y := by
      intro e i
      rcases mem_union.mp i with l|r
      · obtain ⟨j,_,rfl⟩ := mem_image.mp l
        exact j.property
      obtain ⟨x,v,t⟩ := touches.mp r
      exact touches.mpr ⟨x,(mem_sdiff.mp v).1,t⟩
    have dis : Disjoint (A.image Subtype.val) (touched P (Y \ Z)) := by
      apply Finset.disjoint_left.mpr
      intro e i h
      obtain ⟨j,l,rfl⟩ := mem_image.mp i
      obtain ⟨x,v,t⟩ := touches.mp h
      exact (mem_sdiff.mp v).2 (mem_biUnion.mpr ⟨j,l,mem_inter.mpr ⟨t,(mem_sdiff.mp v).1⟩⟩)
    have c := card_le_card inc
    rw [card_union_of_disjoint dis,card_image_of_injective _ Subtype.val_injective] at c
    have k := good (Y \ Z) sdiff_subset
    unfold cost at k
    have := card_sdiff_add_card_eq_card u
    have p : places Z ⊆ A.biUnion M := by
      intro v i
      obtain ⟨j,l,t⟩ := mem_biUnion.mp (used.mp i)
      exact mem_biUnion.mpr ⟨j,l,used.mpr t⟩
    exact le_trans (by rw [slots];omega) (card_le_card p)
  obtain ⟨f,i,h⟩ := (all_card_le_biUnion_card_iff_existsInjective' M).mp hall
  exact ⟨Y,sub,b,f,i,fun e => used.mp (h e)⟩

theorem extend_requests [Fintype V] (sub : X ⊆ H) (pos : X.Nonempty)
    (few : (touched P X).card ≤ 2 * X.card) (inc : ∀ e, P e ⊆ H)
    (large : ∀ e, 2 ≤ (P e).card) (no : RigidFree H P) :
    ∃ Y ⊆ X, Y.Nonempty ∧ ∀ c : V → ℕ, ∃ d : V → ℕ,
      (∀ x ∈ H \ Y, d x = c x) ∧ (∀ x ∈ Y, d x < 4) ∧
      ∀ e ∈ touched P Y, ∃ x ∈ P e, ∃ y ∈ P e, d x ≠ d y := by
  classical
  obtain ⟨Y,u,b,f,i,h⟩ := peel pos few
  let R : Empty → Fin (0+2) → Finset V := Empty.elim
  let Q (e : ↥(touched P Y)) := P e.val
  let r : Booking Q R := ⟨f,fun e => (mem_inter.mp (h e)).1,i,Empty.elim,
    fun t => t.elim,fun p => p.1.elim,fun p => p.1.elim,fun p => p.1.elim,
    fun _ p => p.1.elim⟩
  have free : RigidFree Y Q := by
    intro W s k
    obtain ⟨B,m,n⟩ := no W (s.trans (u.trans sub)) k
    exact ⟨B,m,fun e => n e.val⟩
  obtain ⟨g,p,t⟩ := r.aim (fun e => large e.val) free
  refine ⟨Y,u,b,fun c => ?_⟩
  obtain ⟨d,a,z,v⟩ := outside (A := H \ Y) (Finset.disjoint_left.mpr (fun _ k => (mem_sdiff.mp k).2)) t c
  refine ⟨d,a,z,fun e j => ?_⟩
  let w : ↥(touched P Y) := ⟨e,j⟩
  have l := (p.1 w).1
  refine ⟨_,r.in_old w,_,l,v (r.old w) (mem_inter.mp (h w)).2 ?_ (p.1 w).2.symm⟩
  rw [sdiff_union_of_subset (u.trans sub)]
  exact inc e l

end ThreeEdges.Slots
