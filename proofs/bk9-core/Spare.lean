import Mathlib.Algebra.Field.ZMod
import RankChoice
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! A choice of agreements. Each request offers several pairs of independently
switchable positions. A sparse collection works for arbitrary signs.
See docs/SPARE.md. -/
namespace Spare
open Finset Module Submodule
abbrev K := ZMod 2

section Linear
variable {M E R : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
  [DecidableEq E] [DecidableEq R] [Fintype R]

noncomputable def space (v : E → M) (A : Finset E) := span K (v '' (A : Set E))

noncomputable def binary (v : E → M) : RankChoice.Rank E where
  r A := finrank K (space v A)
  mono h := finrank_mono (span_mono (Set.image_mono h))
  sub A B := by
    have h : space v (A ∪ B) = space v A ⊔ space v B := by
      simp [space,Set.image_union,span_union]
    have l : space v (A ∩ B) ≤ space v A ⊓ space v B :=
      le_inf (span_mono (Set.image_mono (coe_subset.mpr inter_subset_left)))
        (span_mono (Set.image_mono (coe_subset.mpr inter_subset_right)))
    rw [h,add_comm,← finrank_sup_add_finrank_inf_eq (space v A) (space v B)]
    exact Nat.add_le_add_left (finrank_mono l) _
  gain A B h := by
    by_contra! no
    apply (not_le_of_gt h)
    apply finrank_mono
    apply span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    rcases mem_union.mp hx with m|m
    · exact subset_span ⟨x,m,rfl⟩
    by_contra bad
    exact (no x m).not_gt (finrank_lt_finrank_of_lt
      (show space v A < space v (insert x A) from
        lt_of_le_not_ge (span_mono (Set.image_mono (coe_subset.mpr (subset_insert _ _))))
          (fun le => bad (le (subset_span ⟨x,mem_insert_self _ _,rfl⟩)))))

/-- Each request gets one equation, with its own prescribed right hand side. -/
theorem prescribe (v : E → M) (F : R → Finset E)
    (ok : ∀ X : Finset R, X.card ≤ finrank K (space v (X.biUnion F)))
    (rhs : R → E → K) :
    ∃ f : M →ₗ[K] K, ∀ r, ∃ e ∈ F r, f (v e) = rhs r e := by
  obtain ⟨G,hg⟩ := RankChoice.restrict_many (binary v)
    (F := F) (s := univ) (d := 0) (by
      intro t _
      simpa [binary] using (show (t.card : ℤ) ≤ finrank K (space v (t.biUnion F)) by
        exact_mod_cast ok t)) univ Subset.rfl
  obtain ⟨good,sub,one⟩ := hg
  have size (t : Finset R) : t.card ≤ finrank K (space v (t.biUnion G)) := by
    simpa [binary] using good t (subset_univ t)
  have ex (r : R) : (G r).Nonempty := by
    by_contra hn
    have := size {r}
    rw [singleton_biUnion,not_nonempty_iff_eq_empty.mp hn] at this
    unfold space at this
    rw [coe_empty,Set.image_empty,span_empty,finrank_bot] at this
    simp at this
  choose p hp using ex
  have same : space v (univ.biUnion G) = span K (Set.range (fun r => v (p r))) := by
    unfold space
    congr 1
    ext a
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨r,_,m⟩ := mem_biUnion.mp hx
      exact ⟨r,congrArg v (card_le_one_iff.mp (one r (mem_univ r)) (hp r) m)⟩
    · rintro ⟨r,rfl⟩
      exact ⟨_,mem_biUnion.mpr ⟨r,mem_univ r,hp r⟩,rfl⟩
  have li : LinearIndependent K (fun r => v (p r)) := by
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    refine le_antisymm ?_ (finrank_range_le_card _)
    have t := size univ
    rw [same, card_univ] at t
    exact t
  let b := Basis.span li
  obtain ⟨f,hf⟩ := LinearMap.exists_extend (b.constr K (fun r => rhs r (p r)))
  refine ⟨f,fun r => ⟨p r,sub r (hp r),?_⟩⟩
  have he := DFunLike.congr_fun hf (b r)
  rw [Basis.constr_basis] at he
  simpa [b, Basis.span_apply] using he
end Linear

variable {V R D : Type*} [Fintype V] [DecidableEq V]
  [Fintype R] [DecidableEq R] [Fintype D] [DecidableEq D] [Nonempty D]

/-- Each request has one pair per option. We count with multiplicity. -/
def inside (a b : R → D → V) (S : Finset V) :=
  univ.filter fun e : R × D => a e.1 e.2 ∈ S ∧ b e.1 e.2 ∈ S

def Sparse (a b : R → D → V) : Prop :=
  ∀ S : Finset V, S.Nonempty → (inside a b S).card + Fintype.card D ≤
    Fintype.card D * S.card

noncomputable def delta (a b : R → D → V) (e : R × D) : V → K :=
  Pi.basisFun K V (a e.1 e.2) - Pi.basisFun K V (b e.1 e.2)

/-- Collapse all offered pairs in X. Each class of n positions contains
at most |D|(n-1) offers. Its n-1 differences cost that much rank. -/
theorem enough (a b : R → D → V) (sparse : Sparse a b) (X : Finset R) :
    X.card ≤ finrank K (space (delta a b) (X.biUnion fun r => univ.image (Prod.mk r))) := by
  classical
  let F := fun r : R => (univ : Finset D).image (Prod.mk r)
  let P := space (delta a b) (X.biUnion F)
  let f := fun v => P.mkQ (Pi.basisFun K V v)
  let T := univ.image f
  let A := X ×ˢ (univ : Finset D)
  let g := fun e : R × D => f (a e.1 e.2)
  have eq (e : R × D) (m : e ∈ A) : g e = f (b e.1 e.2) := by
    apply (Submodule.Quotient.eq P).mpr
    change delta a b e ∈ P
    exact subset_span ⟨e,mem_biUnion.mpr
      ⟨e.1,(mem_product.mp m).1,mem_image.mpr ⟨e.2,mem_univ _,rfl⟩⟩,rfl⟩
  have count (t) (ht : t ∈ T) :
      (A.filter fun e => g e = t).card + Fintype.card D ≤
      Fintype.card D * (univ.filter fun v => f v = t).card := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ht
    refine le_trans (Nat.add_le_add_right (card_le_card ?_) _)
      (sparse _ ⟨v,mem_filter.mpr ⟨hv,rfl⟩⟩)
    intro e he
    obtain ⟨m,h⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,h⟩,
      mem_filter.mpr ⟨mem_univ _,(eq e m).symm.trans h⟩⟩
  have total := sum_le_sum count
  have sa : (∑ t ∈ T, (A.filter fun e => g e = t).card) = A.card := by
    rw [sum_card_fiberwise_eq_card_filter A T g]
    exact congrArg card (filter_true_of_mem fun e _ =>
      mem_image_of_mem f (mem_univ (a e.1 e.2)))
  have sv : (∑ t ∈ T, (univ.filter fun v => f v = t).card) = Fintype.card V := by
    rw [sum_card_fiberwise_eq_card_filter univ T f,filter_true_of_mem,card_univ]
    exact fun v _ => mem_image_of_mem f (mem_univ v)
  rw [sum_add_distrib,sa,sum_const,smul_eq_mul,← mul_sum,sv] at total
  have dim : finrank K ((V → K) ⧸ P) ≤ T.card := by
    have spanAll : span K (T : Set ((V → K) ⧸ P)) = ⊤ := by
      simp only [T,f,coe_image,coe_univ,Set.image_univ]
      rw [show (fun x => P.mkQ (Pi.basisFun K V x)) = P.mkQ ∘ (Pi.basisFun K V) from rfl,
        Set.range_comp,← map_span,Basis.span_eq,Submodule.map_top,
        LinearMap.range_eq_top.mpr P.mkQ_surjective]
    have l := finrank_span_le_card (R := K) (T : Set ((V → K) ⧸ P))
    rw [spanAll,finrank_top] at l
    simpa using l
  have n := P.finrank_quotient_add_finrank
  rw [finrank_pi] at n
  rw [show A.card = X.card * Fintype.card D by simp [A],← Nat.add_mul,
    Nat.mul_comm (Fintype.card D)] at total
  have := Nat.le_of_mul_le_mul_right total (Fintype.card_pos (α := D))
  change X.card ≤ finrank K P
  omega

theorem switches (a b : R → D → V) (sparse : Sparse a b) (rhs : R → D → K) :
    ∃ z : V → K, ∀ r, ∃ d, z (a r d) - z (b r d) = rhs r d := by
  obtain ⟨f,h⟩ := prescribe (delta a b) _ (enough a b sparse) (fun r e => rhs r e.2)
  refine ⟨fun v => f (Pi.basisFun K V v),fun r => ?_⟩
  obtain ⟨e,he,hf⟩ := h r
  obtain ⟨d,_,rfl⟩ := mem_image.mp he
  exact ⟨d,by simpa [delta] using hf⟩

#print axioms switches
end Spare
