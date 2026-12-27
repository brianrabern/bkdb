import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Powerset

/-! Partial independent representatives. The rank axioms used here are
monotonicity, submodularity and the existence of a single augmenting
element whenever adjoining a set increases rank. -/
namespace RankChoice
open Finset
variable {I E : Type*} [DecidableEq I] [DecidableEq E]

structure Rank (E : Type*) [DecidableEq E] where
  r : Finset E → ℕ
  mono : ∀ {A B}, A ⊆ B → r A ≤ r B
  sub : ∀ A B, r (A ∩ B) + r (A ∪ B) ≤ r A + r B
  gain : ∀ A B, r A < r (A ∪ B) → ∃ x ∈ B, r A < r (insert x A)

variable (R : Rank E) {F : I → Finset E} {s : Finset I} {d : ℤ}

def Good (F : I → Finset E) (s : Finset I) (d : ℤ) :=
  ∀ t ⊆ s, t.card ≤ R.r (t.biUnion F) + d

def Tight (F : I → Finset E) (t : Finset I) (d : ℤ) :=
  t.card = R.r (t.biUnion F) + d

theorem join (ok : Good R F s d) {a b : Finset I}
    (ma : a ⊆ s) (mb : b ⊆ s) (ta : Tight R F a d) (tb : Tight R F b d) :
    Tight R F (a ∪ b) d := by
  have uv := ok _ (union_subset ma mb)
  have iv := ok _ (Subset.trans (inter_subset_left (s₂ := b)) ma)
  have h := R.sub (a.biUnion F) (b.biUnion F)
  have inc : (a ∩ b).biUnion F ⊆ a.biUnion F ∩ b.biUnion F :=
    subset_inter (biUnion_subset_biUnion_of_subset_left _ inter_subset_left)
      (biUnion_subset_biUnion_of_subset_left _ inter_subset_right)
  have m := R.mono inc
  have c := card_union_add_card_inter a b
  unfold Tight at *
  rw [union_biUnion] at uv ⊢
  omega

omit [DecidableEq I] in
theorem persists {A B : Finset E} {x : E} (ab : A ⊆ B)
    (rise : R.r B < R.r (insert x B)) : R.r A < R.r (insert x A) := by
  have h := R.sub (insert x A) B
  have l := R.mono (subset_inter (subset_insert x A) ab)
  have u := R.mono (show insert x B ⊆ insert x A ∪ B from
    insert_subset (mem_union_left _ (mem_insert_self _ _)) subset_union_right)
  omega

/-- One choice that augments all tight sets avoiding i. -/
theorem pick (ok : Good R F s d) {i : I} (hi : i ∈ s) :
    ∃ P ⊆ F i, P.card ≤ 1 ∧ ∀ t ⊆ s, i ∉ t → Tight R F t d →
      R.r (t.biUnion F) < R.r (t.biUnion F ∪ P) := by
  classical
  let H := s.powerset.filter fun a => i ∉ a ∧ Tight R F a d
  by_cases ex : H.Nonempty
  · obtain ⟨a,ha,largest⟩ := exists_max_image H card ex
    obtain ⟨sub,miss,tight⟩ := mem_filter.mp ha
    have ma := mem_powerset.mp sub
    have plus := ok _ (insert_subset hi ma)
    rw [card_insert_of_notMem miss,biUnion_insert,union_comm] at plus
    have rise : R.r (a.biUnion F) < R.r (a.biUnion F ∪ F i) := by
      unfold Tight at tight
      omega
    obtain ⟨x,m,g⟩ := R.gain _ _ rise
    refine ⟨{x},singleton_subset_iff.mpr m,by simp,?_⟩
    intro t mt it ht
    have mem : a ∪ t ∈ H := mem_filter.mpr
      ⟨mem_powerset.mpr (union_subset ma mt),by simp [miss,it],join R ok ma mt tight ht⟩
    have eq := eq_of_subset_of_card_le (show a ⊆ a ∪ t from subset_union_left)
      (largest _ mem)
    have sub' : t ⊆ a := eq.symm ▸ (show t ⊆ a ∪ t from subset_union_right)
    rw [union_comm,singleton_union]
    exact persists R (biUnion_subset_biUnion_of_subset_left _ sub') g
  · exact ⟨∅,empty_subset _,by simp,fun t mt it ht =>
      (ex ⟨t,mem_filter.mpr ⟨mem_powerset.mpr mt,it,ht⟩⟩).elim⟩

theorem restrict_one (ok : Good R F s d) {i : I} (hi : i ∈ s) :
    ∃ G : I → Finset E, Good R G s d ∧ (∀ j, G j ⊆ F j) ∧
      (G i).card ≤ 1 ∧ ∀ j, j ≠ i → G j = F j := by
  obtain ⟨P,sub,one,rise⟩ := pick R ok hi
  let G := fun j => if j = i then P else F j
  have same {t : Finset I} (m : i ∉ t) : t.biUnion G = t.biUnion F := by
    apply biUnion_congr rfl
    intro j hj
    have n : j ≠ i := by rintro rfl; contradiction
    simp [G,n]
  refine ⟨G,?_,?_,by simpa [G] using one,fun j n => by simp [G,n]⟩
  · intro t mt
    by_cases h : i ∈ t
    · have sm := Subset.trans (erase_subset i t) mt
      have l := ok _ sm
      have c := card_erase_add_one h
      have eq : t.biUnion G = (t.erase i).biUnion F ∪ P := by
        conv => lhs; rw [← insert_erase h,biUnion_insert,same (notMem_erase i t)]
        simp [G,union_comm]
      rw [eq]
      by_cases ht : Tight R F (t.erase i) d
      · have := rise _ sm (notMem_erase _ _) ht
        omega
      · unfold Tight at ht
        have := R.mono (show (t.erase i).biUnion F ⊆ (t.erase i).biUnion F ∪ P
          from subset_union_left)
        omega
    · rw [same h]
      exact ok _ mt
  · intro j
    by_cases n : j = i
    · subst j
      simpa [G] using sub
    · simp [G,n]

theorem restrict_many (ok : Good R F s d) (a : Finset I) (sub : a ⊆ s) :
    ∃ G : I → Finset E, Good R G s d ∧ (∀ j, G j ⊆ F j) ∧
      ∀ i ∈ a, (G i).card ≤ 1 := by
  induction a using Finset.induction_on with
  | empty => exact ⟨F,ok,fun _ => Subset.rfl,by simp⟩
  | @insert i a h ih =>
    obtain ⟨G,hg,gs,sg⟩ := ih (Subset.trans (subset_insert i a) sub)
    obtain ⟨K,hk,ks,o,_⟩ := restrict_one R hg (sub (mem_insert_self i a))
    refine ⟨K,hk,fun j => Subset.trans (ks j) (gs j),?_⟩
    intro j m
    rcases mem_insert.mp m with rfl|u
    · exact o
    · exact (card_le_card (ks j)).trans (sg j u)

/-- The partial Rado theorem. A negative d asks for additional rank
from the fixed background columns already included in R.r ∅. -/
theorem representatives (ok : Good R F s d) :
    ∃ G : I → Finset E, (∀ i ∈ s, G i ⊆ F i ∧ (G i).card ≤ 1) ∧
      s.card ≤ R.r (s.biUnion G) + d := by
  obtain ⟨G,hg,gs,sg⟩ := restrict_many R ok s Subset.rfl
  exact ⟨G,fun i m => ⟨gs i,sg i m⟩,hg s Subset.rfl⟩

/-- The two applications of partial representatives in the two-bit proof.
R is the rank of selected columns with the two ordinary blocks present.
For each collection of cliques J, H J is the rank on the two copies of
the rows. The rank of a lifted matrix bounds every such row selection
(transfer). The linear algebra giving these data is in docs/TWO_BITS.md. -/
theorem two_stage {L A : Type*} [DecidableEq L] [DecidableEq A]
    (U : Finset L) (H : Finset I → Rank A) (copies : L → Finset A)
    (r b : Finset L → ℕ) (q : Finset I → Finset L → ℕ)
    (rows : ∀ J ⊆ s, ∀ X ⊆ U, (H J).r (X.biUnion copies) = r X + q J X)
    (base : ∀ J ⊆ s, ∀ X ⊆ U, r X ≤ q J X)
    (extra : ∀ J ⊆ s, ∀ X ⊆ U, b X ≤ q J X + 2*(s.card-J.card))
    (transfer : ∀ J ⊆ s, ∀ G : L → Finset A,
      (∀ x ∈ U, G x ⊆ copies x ∧ (G x).card ≤ 1) →
      (H J).r (U.biUnion G) ≤ R.r (J.biUnion F))
    (test : ∀ X ⊆ U, 2*X.card ≤ 3*r X + b X + 1) :
    ∃ P : I → Finset E, (∀ i ∈ s, P i ⊆ F i ∧ (P i).card ≤ 1) ∧
      U.card ≤ R.r (s.biUnion P) := by
  have ok : Good R F s ((s.card : ℤ) - U.card) := by
    intro J js
    have l := card_le_card js
    have good : Good (H J) copies U ((s.card : ℤ) - J.card) := by
      intro X xu
      rw [rows J js X xu]
      have := test X xu
      have := base J js X xu
      have := extra J js X xu
      omega
    obtain ⟨G,hg,rk⟩ := representatives (H J) good
    have := transfer J js G hg
    omega
  obtain ⟨P,small,hi⟩ := representatives R ok
  exact ⟨P,small,by omega⟩

#print axioms two_stage
#print axioms pick
#print axioms representatives
end RankChoice
