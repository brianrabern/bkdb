import SpareBit
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # A family which cannot be isolated has a binary dependence -/
namespace ThreeEdges.Rotate
open Finset
open scoped Classical
variable {J I V : Type} [Fintype J] [DecidableEq I] {b : V → I} {R : J → Finset V}

def Circuit (b : V → I) (R : J → Finset V) :=
  ∃ A : Finset J, A.Nonempty ∧ ∀ i, Even (∑ j ∈ A, (slice b (R j) i).card)

/-- A failed attempt to isolate j gives a dependence containing j. -/
theorem circuit (fail : ¬ Isolate b R) : Circuit b R := by
  classical
  let L : (I → ZMod 2) →ₗ[ZMod 2] (J → ZMod 2) :=
    { toFun := fun f j => ∑ x ∈ R j, f (b x)
      map_add' := by intros;ext;simp [sum_add_distrib]
      map_smul' := by intros;ext;simp [Finset.mul_sum] }
  let e : J → J → ZMod 2 := fun j k => if k = j then 1 else 0
  have miss : ∃ j, e j ∉ LinearMap.range L := by
    by_contra! no
    apply fail
    intro j
    obtain ⟨f,m⟩ := no j
    refine ⟨fun i => decide (f i = 1),fun k => ?_⟩
    have q : ∀ a : ZMod 2, (if a = 1 then 1 else 0 : ZMod 2) = a := by decide
    have l : ∑ x ∈ R k, f (b x) = e j k := congrFun m k
    simp only [decide_eq_true_eq,← ZMod.natCast_eq_one_iff_odd,card_filter,Nat.cast_sum,
      apply_ite Nat.cast,Nat.cast_one,Nat.cast_zero,q,l,e]
    split <;> simp_all only [zero_ne_one,iff_self]
  obtain ⟨j,n⟩ := miss
  obtain ⟨φ,h,k⟩ := Submodule.exists_dual_map_eq_bot_of_notMem n inferInstance
  let A := univ.filter fun t => φ (e t) ≠ 0
  refine ⟨A,⟨j,mem_filter.mpr ⟨mem_univ _,h⟩⟩,fun i => ?_⟩
  let f : I → ZMod 2 := fun u => if u = i then 1 else 0
  have van : φ (L f) = 0 := by
    have v : φ (L f) ∈ (LinearMap.range L).map φ := ⟨L f,⟨f,rfl⟩,rfl⟩
    rwa [k,Submodule.mem_bot] at v
  have exp : L f = ∑ t, L f t • e t := by
    ext u
    simp [Finset.sum_apply,e]
  rw [exp,map_sum] at van
  have one : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  rw [← ZMod.natCast_eq_zero_iff_even,Nat.cast_sum]
  unfold A
  rw [sum_filter]
  apply Eq.trans _ van
  apply sum_congr rfl
  intro t _
  have coord : L f t = ((slice b (R t) i).card : ZMod 2) := by
    change (∑ x ∈ R t, f (b x)) = _
    simp only [slice,card_filter,f,Nat.cast_sum,apply_ite Nat.cast,Nat.cast_one,Nat.cast_zero]
  rw [map_smul,smul_eq_mul,coord]
  split
  next a => rw [one _ a,mul_one]
  next a => rw [not_not.mp a,mul_zero]

end ThreeEdges.Rotate
