import BipartiteColour

/-! # XI §3. One high serving two requests in the fourth matching -/

namespace BK9.V3.Requests
open Finset
variable {I L R : Type*} [DecidableEq I] [DecidableEq L] [DecidableEq R]
variable {E : Finset I} {left : I → L} {right : I → R} {x y : I}

/-- The degree-four left vertices other than the one at x still admit a
matching after forbidding two more edges and the right endpoint of x,
provided each single left group still has an available edge. -/
theorem shared_matching [Finite L] (ha : x ∈ E)
    (three : ∀ r, edgeDegree E right r ≤ 3)
    (Y : Finset I) (small : Y.card ≤ 2)
    (single : ∀ l, edgeDegree E left l = 4 → l ≠ left x →
      ∃ e ∈ E, left e = l ∧ right e ≠ right x ∧ e ∉ Y) :
    ∃ pick : {l // edgeDegree E left l = 4 ∧ l ≠ left x} → I,
      (∀ l, pick l ∈ E ∧ left (pick l) = l.val ∧ right (pick l) ≠ right x ∧ pick l ∉ Y) ∧
        Function.Injective (fun l => right (pick l)) := by
  classical
  let A := {l // edgeDegree E left l = 4 ∧ l ≠ left x}
  let offer (l : A) := (E.filter fun e =>
    left e = l.val ∧ right e ≠ right x ∧ e ∉ Y).image right
  have hall (T : Finset A) : T.card ≤ (T.biUnion offer).card := by
    let S := T.image Subtype.val
    let F := E.filter fun e => left e ∈ S
    have count : F.card = T.card * 4 := by
      have reg (l) (hl : l ∈ S) : (E.filter fun e => left e = l).card = 4 := by
        obtain ⟨a,_,rfl⟩ := mem_image.mp hl
        exact a.property.1
      unfold F
      rw [← sum_card_fiberwise_eq_card_filter,sum_const_nat reg]
      exact congrArg (· * 4) (card_image_of_injective _ Subtype.val_injective)
    let good := F.filter fun e => right e ≠ right x ∧ e ∉ Y
    have maps : Set.MapsTo right (↑good) (↑(T.biUnion offer)) := by
      intro e he
      obtain ⟨h,ok⟩ := mem_filter.mp he
      obtain ⟨he,k⟩ := mem_filter.mp h
      obtain ⟨l,hl,eq⟩ := mem_image.mp k
      exact mem_biUnion.mpr ⟨l,hl,mem_image_of_mem _ (mem_filter.mpr ⟨he,eq.symm,ok⟩)⟩
    have upper : good.card ≤ (T.biUnion offer).card * 3 := by
      rw [card_eq_sum_card_fiberwise maps]
      apply sum_le_card_nsmul
      intro r _
      have sub : good ⊆ E := (filter_subset ..).trans (filter_subset ..)
      exact (card_le_card (filter_subset_filter _ sub)).trans (three r)
    let blocked := E.filter fun e => right e = right x
    have hit : x ∈ blocked := mem_filter.mpr ⟨ha,rfl⟩
    have cover : F ⊆ good ∪ (Y ∪ blocked.erase x) := by
      intro e he
      obtain ⟨heE,el⟩ := mem_filter.mp he
      obtain ⟨l,_,eq⟩ := mem_image.mp el
      have ne : e ≠ x := by rintro rfl; exact l.property.2 eq
      by_cases ey : e ∈ Y
      · exact mem_union_right _ (mem_union_left _ ey)
      by_cases r : right e = right x
      · exact mem_union_right _ (mem_union_right _ (mem_erase.mpr ⟨ne,mem_filter.mpr ⟨heE,r⟩⟩))
      · exact mem_union_left _ (mem_filter.mpr ⟨he,r,ey⟩)
    have := (card_le_card cover).trans (card_union_le ..)
    have := card_union_le Y (blocked.erase x)
    have := card_erase_add_one hit
    have : blocked.card ≤ 3 := three _
    by_cases one : T.card = 1
    · obtain ⟨a,eq⟩ := card_eq_one.mp one
      obtain ⟨e,he,l,r,k⟩ := single a.val a.property.1 a.property.2
      rw [one]
      exact card_pos.mpr ⟨right e,mem_biUnion.mpr ⟨a,eq.symm ▸ mem_singleton_self _,
        mem_image_of_mem _ (mem_filter.mpr ⟨he,l,r,k⟩)⟩⟩
    omega
  obtain ⟨dest,inj,hit⟩ := (all_card_le_biUnion_card_iff_existsInjective' offer).mp hall
  have chooseEdge (l : A) : ∃ e ∈ E, left e = l.val ∧ right e ≠ right x ∧ e ∉ Y ∧
      right e = dest l := by
    obtain ⟨e,he,eq⟩ := mem_image.mp (hit l)
    obtain ⟨he,lft,r,ne⟩ := mem_filter.mp he
    exact ⟨e,he,lft,r,ne,eq⟩
  choose pick mem l r ne eq using chooseEdge
  exact ⟨pick,fun a => ⟨mem a,l a,r a,ne a⟩,fun {u v} k => inj ((eq u).symm.trans (k.trans (eq v)))⟩

/-- A shared edge x gets colour four, avoided at every edge of Y. -/
theorem shared_colouring [Finite L] [Finite R] (hx : x ∈ E) {Y : Finset I}
    (hy : Y ⊆ E) (xy : x ∉ Y) (small : Y.card ≤ 2)
    (single : ∀ l, edgeDegree E left l = 4 → l ≠ left x →
      ∃ e ∈ E, left e = l ∧ right e ≠ right x ∧ e ∉ Y)
    (four : ∀ l, edgeDegree E left l ≤ 4) (three : ∀ r, edgeDegree E right r ≤ 3) :
    ∃ c, EdgeColouring E left right 4 c ∧ c x = 3 ∧ ∀ y ∈ Y, c y < 3 := by
  classical
  let A := {l // edgeDegree E left l = 4 ∧ l ≠ left x}
  let := Fintype.ofFinite A
  obtain ⟨pick,good,inj⟩ := shared_matching (left := left) hx three Y small single
  let M := insert x (univ.image pick)
  have xm : x ∈ M := mem_insert_self ..
  have no (y) (hy : y ∈ Y) : y ∉ M := by
    intro k
    obtain ⟨a,_,eq⟩ := mem_image.mp ((mem_insert.mp k).resolve_left (fun e => xy (e ▸ hy)))
    exact (good a).2.2.2 (eq.symm ▸ hy)
  have li : Set.InjOn left M := by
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
  have ri : Set.InjOn right M := by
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
  have less (l) : edgeDegree (E \ M) left l ≤ 3 := by
    have sub := filter_subset_filter (fun i => left i = l) (show E \ M ⊆ E from sdiff_subset)
    have le : edgeDegree (E \ M) left l ≤ edgeDegree E left l := card_le_card sub
    have := four l
    by_cases eq : edgeDegree E left l = 4
    · obtain ⟨e,he,em,el⟩ : ∃ e ∈ E, e ∈ M ∧ left e = l := by
        by_cases lft : l = left x
        · exact ⟨x,hx,xm,lft.symm⟩
        let a : A := ⟨l,eq,lft⟩
        exact ⟨pick a,(good a).1,mem_insert_of_mem (mem_image_of_mem _ (mem_univ a)),(good a).2.1⟩
      have strict : edgeDegree (E \ M) left l < edgeDegree E left l :=
        card_lt_card ((ssubset_iff_of_subset sub).mpr
          ⟨e,mem_filter.mpr ⟨he,el⟩,fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 em⟩)
      omega
    · omega
  have right_le (r) : edgeDegree (E \ M) right r ≤ 3 :=
    (card_le_card (filter_subset_filter _ sdiff_subset)).trans (three r)
  obtain ⟨c,hc⟩ := bipartite_edge_colouring (E \ M) left right 3 less right_le
  exact ⟨_,hc.add_matching li ri,ite_eq_left xm,by
    intro y h
    rw [ite_eq_right (no y h)]; exact hc.bound y (mem_sdiff.mpr ⟨hy h,no y h⟩)⟩

end BK9.V3.Requests
