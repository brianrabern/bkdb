import Eight
open Finset
namespace BK9.F
variable {I : Type} [Fintype I]

/-- A failed extension at t traps all old lists on a large subset in its
original palette. No untouched list on that subset contains t. -/
theorem trap {L : I → Finset ℕ} {f : I → ℕ} (inj : Function.Injective f)
    (legal : ∀ i, f i ∈ L i) (D : I → Prop) [DecidablePred D] {t : ℕ}
    (size : ∀ i, Fintype.card I ≤ (L i).card + if D i then 1 else 2)
    (no : ¬ ∃ g : I → ℕ, Function.Injective g ∧ ∀ i, g i ∈ L i ∧ (D i → g i ≠ t)) :
    ∃ S : Finset I, Fintype.card I ≤ S.card + 1 ∧
      (∀ i ∈ S, L i ⊆ S.image f) ∧ ∀ i ∈ S, ¬ D i → t ∉ L i := by
  let A i := (L i).filter fun j => D i → j ≠ t
  have fail : ¬ ∀ S : Finset I, S.card ≤ (S.biUnion A).card := by
    intro h
    obtain ⟨g,hg,hg'⟩ := (all_card_le_biUnion_card_iff_exists_injective A).mp h
    exact no ⟨g,hg,fun i => mem_filter.mp (hg' i)⟩
  push Not at fail
  obtain ⟨S, hs⟩ := fail
  let B := S.biUnion A
  have le : ∀ i ∈ S, L i ⊆ insert t B := by
    intro i hi j hj
    exact mem_insert.mpr (or_iff_not_imp_left.mpr fun ne =>
      mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hj,fun _ => ne⟩⟩)
  have sb : S.image f ⊆ insert t B := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact le i hi (legal i)
  have eq := eq_of_subset_of_card_le sb (by
    rw [card_image_of_injective _ inj]
    exact (card_insert_le ..).trans (by change B.card < S.card at hs; omega))
  have nt : t ∉ B := by
    intro ht
    rw [insert_eq_of_mem ht] at eq
    have := congrArg Finset.card eq
    rw [card_image_of_injective _ inj] at this
    change B.card < S.card at hs
    omega
  have sub : ∀ i ∈ S, L i ⊆ S.image f := by rw [eq]; exact le
  refine ⟨S,?_,sub,fun i hi hn h => nt (mem_biUnion.mpr
    ⟨i,hi,mem_filter.mpr ⟨h,fun d => absurd d hn⟩⟩)⟩
  have ht : t ∈ S.image f := by rw [eq]; exact mem_insert_self .. 
  obtain ⟨i,hi,hit⟩ := mem_image.mp ht
  have di : D i := by
    by_contra nd
    exact nt (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hit ▸ legal i,fun d => absurd d nd⟩⟩)
  have h₁ := size i
  rw [ite_eq_left di] at h₁
  have h₂ := card_le_card (sub i hi)
  rw [card_image_of_injective _ inj] at h₂
  omega

theorem two_missed [DecidableEq I] {L : I → Finset ℕ} {f : I → ℕ} (inj : Function.Injective f)
    (legal : ∀ i, f i ∈ L i) (D : I → Prop) [DecidablePred D] {X : Finset ℕ}
    (size : ∀ i, Fintype.card I ≤ (L i).card + if D i then 1 else 2)
    (no : ∀ t ∈ X, ¬ ∃ g : I → ℕ, Function.Injective g ∧ ∀ i, g i ∈ L i ∧ (D i → g i ≠ t))
    {a b : I} (ha : ¬ D a) (hb : ¬ D b) (ab : a ≠ b) : X.card ≤ 2 := by
  by_contra! h
  have miss : ∀ i, ¬ D i → ∃ S : Finset I, Fintype.card I ≤ S.card + 1 ∧
      (∀ j ∈ S, L j ⊆ S.image f) ∧ i ∉ S := by
    intro i hi
    by_contra! bad
    have small : L i ∪ X ⊆ univ.image f := by
      intro j hj
      rcases mem_union.mp hj with hj | hj
      · obtain ⟨t,ht⟩ := card_pos.mp (show 0 < X.card by omega)
        obtain ⟨S,hs,sub,-⟩ := trap inj legal D size (no t ht)
        exact image_mono f (subset_univ S) (sub i (bad S hs sub) hj)
      · by_contra notin
        exact no j hj ⟨f,inj,fun k => ⟨legal k,fun _ e => notin
          (mem_image.mpr ⟨k,mem_univ _,e⟩)⟩⟩
    have dis : Disjoint (L i) X := by
      rw [disjoint_left]
      intro t ht hx
      obtain ⟨S,hs,sub,avoid⟩ := trap inj legal D size (no t hx)
      exact avoid i (bad S hs sub) hi ht
    have bound := card_le_card small
    rw [card_union_of_disjoint dis, card_image_of_injective _ inj,card_univ] at bound
    have := size i
    rw [ite_eq_right hi] at this
    omega
  obtain ⟨S,hs,sub,sa⟩ := miss a ha
  obtain ⟨T,ht,tub,tb⟩ := miss b hb
  have large (s : Finset I) (u : Fintype.card I ≤ s.card + 1) (v : I) (w : v ∉ s) :
      insert v s = univ := eq_univ_of_card _ (by
        have := card_le_univ (insert v s)
        rw [card_insert_of_notMem w] at this ⊢
        omega)
  have ss := large _ hs a sa
  have tt := large _ ht b tb
  obtain ⟨j,hj,ja,jb⟩ : ∃ j, D j ∧ j ≠ a ∧ j ≠ b := by
    obtain ⟨t,tx⟩ := card_pos.mp (show 0 < X.card by omega)
    by_contra! hn
    apply no t tx
    refine ⟨f,inj,fun j => ⟨legal j,fun d _ => ?_⟩⟩
    exact hb ((hn j d (fun e => ha (e ▸ d))) ▸ d)
  have js := (mem_insert.mp (show j ∈ insert a S from ss.symm ▸ mem_univ j)).resolve_left ja
  have jt := (mem_insert.mp (show j ∈ insert b T from tt.symm ▸ mem_univ j)).resolve_left jb
  have h₁ := size j
  rw [ite_eq_left hj] at h₁
  have h₂ := card_le_univ (insert a S)
  rw [card_insert_of_notMem sa] at h₂
  have eq := eq_of_subset_of_card_le (sub j js) (by rw [card_image_of_injective _ inj]; omega)
  have bs := (mem_insert.mp (show b ∈ insert a S from ss.symm ▸ mem_univ b)).resolve_left ab.symm
  have bj : f b ∈ L j := by rw [eq]; exact mem_image_of_mem _ bs
  obtain ⟨k,hk,ek⟩ := mem_image.mp (tub j jt bj)
  exact tb (inj ek ▸ hk)
end BK9.F
