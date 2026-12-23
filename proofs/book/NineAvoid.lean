import NineCount

/-! # Three five-lists against four forbidden sets -/

namespace ThreeEdges.Support.Policy
open Finset
namespace Avoid
variable {A B C D : Finset ℕ} {F : Finset (Finset ℕ)} {a : ℕ}

theorem finish {n k : ℕ} (b : n+1 ≤ B.card) (c : n+1 ≤ C.card)
    (size : F.card ≤ k) (room : 2*k < n*(n+1)) (big : ∀ L ∈ F, 2 ≤ L.card) :
    ∃ u ∈ B, ∃ v ∈ C, u ≠ v ∧ ∀ L ∈ F, ¬ L ⊆ {u,v} := by
  let H := {L ∈ F | L.card = 2}
  have upper : (H.biUnion offDiag).card ≤ k*2 := by
    apply card_biUnion_le.trans
    apply le_trans _ (Nat.mul_le_mul_right 2 ((card_filter_le F (fun L => L.card = 2)).trans size))
    rw [← smul_eq_mul,← sum_const]
    exact sum_le_sum fun L h => by rw [offDiag_card,(mem_filter.mp h).2]
  have lt : (H.biUnion offDiag ∪ B.diag).card < (B ×ˢ C).card := by
    apply lt_of_le_of_lt (card_union_le ..)
    rw [diag_card,card_product]
    have le := Nat.mul_le_mul_left B.card c
    rw [Nat.mul_add,Nat.mul_one] at le
    have := Nat.mul_le_mul_right n b
    rw [Nat.mul_comm (n+1)] at this
    omega
  obtain ⟨⟨u,v⟩,inBC,out⟩ := exists_mem_notMem_of_card_lt_card lt
  obtain ⟨hu,hv⟩ := mem_product.mp inBC
  have ne : u ≠ v := fun e => out (mem_union_right _ (mem_diag.mpr ⟨hu,e⟩))
  refine ⟨u,hu,v,hv,ne,?_⟩
  intro L h sub
  have eq := eq_of_subset_of_card_le sub (card_le_two.trans (big _ h))
  subst L
  exact out (mem_union_left _ (mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨h,by simp [ne]⟩,
    mem_offDiag.mpr ⟨mem_insert_self ..,by simp,ne⟩⟩))

def Win (A B C : Finset ℕ) (F : Finset (Finset ℕ)) : Prop :=
  ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∀ L ∈ F, ¬ L ⊆ {a,b,c}

variable (b : 5 ≤ B.card) (c : 5 ≤ C.card) (size : F.card ≤ 4)
    (big : ∀ L ∈ F, 2 ≤ L.card)
include b c size big

theorem free (ha : a ∈ A) (off : ∀ L ∈ F, L.card = 2 → a ∉ L) : Win A B C F := by
  have large (L) (h : L ∈ F) : 2 ≤ (L.erase a).card := by
    by_cases eq : L.card = 2
    · rw [erase_eq_of_notMem (off L h eq),eq]
    have := big L h
    rw [card_erase_eq_ite]
    split <;> omega
  obtain ⟨u,hu,v,hv,ne,ok⟩ := finish (n := 3) (B := B.erase a) (C := C.erase a)
    (by rw [card_erase_eq_ite]; split <;> omega) (by rw [card_erase_eq_ite]; split <;> omega)
    (F := F.image (fun L => L.erase a)) (card_image_le.trans size) (by decide)
    (by intro _ h; obtain ⟨L,hl,rfl⟩ := mem_image.mp h; exact large L hl)
  refine ⟨_,ha,u,mem_of_mem_erase hu,v,mem_of_mem_erase hv,(mem_erase.mp hu).1.symm,
    (mem_erase.mp hv).1.symm,ne,?_⟩
  exact fun L h sub => ok _ (mem_image_of_mem _ h) fun _ k =>
    (mem_insert.mp (sub (mem_of_mem_erase k))).resolve_left (mem_erase.mp k).1

theorem three (first : 5 ≤ A.card) (few : (F.filter fun L => L.card = 2).card ≤ 3) :
    Win A B C F := by
  let P := F.filter fun L => L.card = 2
  by_cases miss : ∃ a ∈ A, ∀ L ∈ F, L.card = 2 → a ∉ L
  · obtain ⟨a,i,h⟩ := miss
    exact free b c size big i h
  push Not at miss
  have lb : A.card ≤ P.card * 2 := by
    apply le_trans _ (show (P.biUnion id).card ≤ _ from card_biUnion_le.trans ?_)
    · exact card_le_card fun a i => by
        obtain ⟨L,h,t,k⟩ := miss a i
        exact mem_biUnion.mpr ⟨L,mem_filter.mpr ⟨h,t⟩,k⟩
    rw [← smul_eq_mul,← sum_const]
    exact sum_le_sum fun L i => (mem_filter.mp i).2.le
  change P.card ≤ 3 at few
  have eq : P.card = 3 := by omega
  let H := F.filter fun L => L.card ≤ 3
  have sub : P ⊆ H := fun _ i => mem_filter.mpr ⟨(mem_filter.mp i).1,by rw [(mem_filter.mp i).2]; decide⟩
  have small : ∑ L ∈ H, L.card ≤ 9 := by
    have ls := (card_filter_le F (fun L => L.card ≤ 3)).trans size
    change H.card ≤ 4 at ls
    rw [← sum_sdiff sub]
    have d := card_sdiff_add_card_eq_card sub
    have low : ∑ L ∈ P, L.card ≤ P.card * 2 := by
      rw [← smul_eq_mul,← sum_const]
      exact sum_le_sum fun L i => (mem_filter.mp i).2.le
    have hi : ∑ L ∈ H \ P, L.card ≤ (H \ P).card * 3 := by
      rw [← smul_eq_mul,← sum_const]
      exact sum_le_sum fun L i => (mem_filter.mp (mem_sdiff.mp i).1).2
    omega
  let rel (a : ℕ) (L : Finset ℕ) := a ∈ L
  have one : ∃ a ∈ A, (H.bipartiteAbove rel a).card ≤ 1 := by
    by_contra! no
    have le : A.card * 2 ≤ ∑ a ∈ A, (H.bipartiteAbove rel a).card := by
      rw [← smul_eq_mul,← sum_const]
      exact sum_le_sum no
    rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow] at le
    have := le.trans ((sum_le_sum fun L _ => card_le_card
      (show A.bipartiteBelow rel L ⊆ L from fun _ i => (mem_filter.mp i).2)).trans small)
    omega
  obtain ⟨a,ha,lo⟩ := one
  obtain ⟨D,d,two,ad⟩ := miss a ha
  have dp : D ∈ P := mem_filter.mpr ⟨d,two⟩
  obtain ⟨u,hu,v,hv,ne,ok⟩ := finish (n := 2) (k := 2) (B := B \ D) (C := C \ D)
    (by have := le_card_sdiff D B; omega) (by have := le_card_sdiff D C; omega)
    (F := P.erase D) (by rw [card_erase_of_mem dp,eq]) (by decide)
    (fun L h => big L (mem_filter.mp (mem_of_mem_erase h)).1)
  obtain ⟨ub,ud⟩ := mem_sdiff.mp hu
  obtain ⟨vc,vd⟩ := mem_sdiff.mp hv
  refine ⟨a,ha,u,ub,v,vc,fun e => ud (e ▸ ad),fun e => vd (e ▸ ad),ne,?_⟩
  intro L h inc
  have le := (card_le_card inc).trans (card_insert_le ..)
  have le3 : L.card ≤ 3 := le.trans (Nat.add_le_add_right card_le_two 1)
  have diff : L ≠ D := by
    rintro rfl
    have l : L ⊆ {a} := by
      intro x hx
      rcases mem_insert.mp (inc hx) with rfl | hit
      · simp
      rcases mem_insert.mp hit with rfl | hit
      · exact (ud hx).elim
      exact (vd ((mem_singleton.mp hit) ▸ hx)).elim
    have := card_le_card l
    simp [two] at this
  have out : a ∉ L := fun k => diff (card_le_one.mp lo L
    (show L ∈ H.bipartiteAbove rel a from mem_filter.mpr ⟨mem_filter.mpr ⟨h,le3⟩,k⟩)
    D (mem_filter.mpr ⟨sub dp,ad⟩))
  have l : L ⊆ {u,v} := fun x hx => (mem_insert.mp (inc hx)).resolve_left (fun e => out (e ▸ hx))
  exact ok L (mem_erase.mpr ⟨diff,mem_filter.mpr ⟨h,le_antisymm
    ((card_le_card l).trans card_le_two) (big L h)⟩⟩) l

#print axioms three
end Avoid
end ThreeEdges.Support.Policy
