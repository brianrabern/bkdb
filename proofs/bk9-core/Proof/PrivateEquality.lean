import SeparateMatching

/-! # X §2. Prescribing the same colour on one ordinary and one private edge -/

namespace BK9.V3.Requests
open Finset
variable {I L R : Type*} [DecidableEq I] [DecidableEq L] [DecidableEq R]
variable {E : Finset I} {left : I → L} {right : I → R} {x y : I}

omit [DecidableEq L] [DecidableEq R] in
private theorem keep {D : Type*} {F : Finset I} {f : I → D} (one : Set.InjOn f F) (miss : ∀ e ∈ F, f e ≠ f y) :
      Set.InjOn f ↑(insert y F) := by
    intro e he g hg eq
    rcases mem_insert.mp he with rfl | h <;> rcases mem_insert.mp hg with rfl | k
    · rfl
    · exact (miss _ k eq.symm).elim
    · exact (miss _ h eq).elim
    · exact one h k eq

/-- Remove the private edge y. No demand remains at its left vertex.
A matching containing x saturating all remaining degree-four vertices
can therefore be augmented by y. -/
theorem one_private [Finite L] [Finite R] (hx : x ∈ E) (hy : y ∈ E)
    (apart : left x ≠ left y) (leaf : ∀ e ∈ E, right e = right y → e = y)
    (four : ∀ l, edgeDegree E left l ≤ 4) (three : ∀ r, edgeDegree E right r ≤ 3) :
    ∃ c, EdgeColouring E left right 4 c ∧ c x = 3 ∧ c y = 3 := by
  classical
  let D := E.erase y
  have xy : x ≠ y := fun eq => apart (congrArg left eq)
  have xd : x ∈ D := mem_erase.mpr ⟨xy,hx⟩
  have ds : D ⊆ E := erase_subset ..
  have at_y : edgeDegree D left (left y) < 4 := by
    have sub := filter_subset_filter (fun e => left e = left y) ds
    have lt := card_lt_card ((ssubset_iff_of_subset sub).mpr
      ⟨y,mem_filter.mpr ⟨hy,rfl⟩,fun h => notMem_erase _ _ (mem_filter.mp h).1⟩)
    exact lt_of_lt_of_le lt (four _)
  have other (l) (ne : l ≠ left y) : edgeDegree D left l = edgeDegree E left l := by
    apply congrArg card
    refine Subset.antisymm (filter_subset_filter _ ds) ?_
    intro e he
    obtain ⟨h,k⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun eq => ne (eq ▸ k.symm),h⟩,k⟩
  have cap (r) : edgeDegree D right r ≤ 3 :=
    (card_le_card (filter_subset_filter _ ds)).trans (three r)
  let A := {l // edgeDegree D left l = 4 ∧ l ≠ left x}
  let := Fintype.ofFinite A
  obtain ⟨pick,good,inj⟩ := free_match_avoiding (left := left) xd cap y
  let F := insert x (univ.image pick)
  have sub : F ⊆ D := by
    apply insert_subset xd
    exact image_subset_iff.mpr (fun a _ => (good a).1)
  have li : Set.InjOn left F := by
    intro e he f hf eq
    rcases mem_insert.mp he with rfl | h <;> rcases mem_insert.mp hf with rfl | k
    · rfl
    · obtain ⟨a,_,rfl⟩ := mem_image.mp k
      exact (a.property.2 ((good a).2.1.symm.trans eq.symm)).elim
    · obtain ⟨a,_,rfl⟩ := mem_image.mp h
      exact (a.property.2 ((good a).2.1.symm.trans eq)).elim
    · obtain ⟨a,_,rfl⟩ := mem_image.mp h
      obtain ⟨b,_,rfl⟩ := mem_image.mp k
      exact congrArg pick (Subtype.ext ((good a).2.1.symm.trans (eq.trans (good b).2.1)))
  have ri : Set.InjOn right F := by
    intro e he f hf eq
    rcases mem_insert.mp he with rfl | h <;> rcases mem_insert.mp hf with rfl | k
    · rfl
    · obtain ⟨a,_,rfl⟩ := mem_image.mp k
      exact ((good a).2.2.1 eq.symm).elim
    · obtain ⟨a,_,rfl⟩ := mem_image.mp h
      exact ((good a).2.2.1 eq).elim
    · obtain ⟨a,_,rfl⟩ := mem_image.mp h
      obtain ⟨b,_,rfl⟩ := mem_image.mp k
      exact congrArg pick (inj eq)
  let M := insert y F
  have lm : Set.InjOn left M := by
    apply keep (y := y) li
    intro e he eq
    rcases mem_insert.mp he with rfl | k
    · exact apart eq
    obtain ⟨a,_,rfl⟩ := mem_image.mp k
    have h := a.property.1
    rw [(good a).2.1.symm,eq] at h
    omega
  have rm : Set.InjOn right M := by
    apply keep (y := y) ri
    intro e he eq
    exact (mem_erase.mp (sub he)).1 (leaf _ (ds (sub he)) eq)
  have hit (l) (eq : edgeDegree E left l = 4) : ∃ e ∈ E, e ∈ M ∧ left e = l := by
    by_cases ly : l = left y
    · exact ⟨y,hy,mem_insert_self ..,ly.symm⟩
    by_cases lx : l = left x
    · exact ⟨x,hx,mem_insert_of_mem (mem_insert_self ..),lx.symm⟩
    let a : A := ⟨l,(other _ ly).trans eq,lx⟩
    exact ⟨pick a,ds (good a).1,mem_insert_of_mem (mem_insert_of_mem
      (mem_image_of_mem _ (mem_univ a))),(good a).2.1⟩
  have less (l) : edgeDegree (E \ M) left l ≤ 3 := by
    have sub := filter_subset_filter (fun i => left i = l) (show E \ M ⊆ E from sdiff_subset)
    have le : edgeDegree (E \ M) left l ≤ edgeDegree E left l := card_le_card sub
    have := four l
    by_cases eq : edgeDegree E left l = 4
    · obtain ⟨e,he,em,el⟩ := hit l eq
      have strict : edgeDegree (E \ M) left l < edgeDegree E left l :=
        card_lt_card ((ssubset_iff_of_subset sub).mpr
          ⟨e,mem_filter.mpr ⟨he,el⟩,fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 em⟩)
      omega
    · omega
  have right_le (r) : edgeDegree (E \ M) right r ≤ 3 :=
    (card_le_card (filter_subset_filter _ sdiff_subset)).trans (three r)
  obtain ⟨c,hc⟩ := bipartite_edge_colouring (E \ M) left right 3 less right_le
  exact ⟨_,hc.add_matching lm rm,ite_eq_left (mem_insert_of_mem (mem_insert_self ..)),
    ite_eq_left (mem_insert_self ..)⟩

end BK9.V3.Requests
