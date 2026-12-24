import TripleSaturated
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Counting the disjoint families of saturated selectors for the
three choices of the fixed color. -/
namespace TripleSaturated
open Finset
open scoped Classical

variable {V U : Type} {E : C → Type}

/-- One board for each target z. Every active row contributes an edge
colored by the common reading of its stationary pair. -/
structure Scene (V U : Type) (E : C → Type) where
  board : ∀ z, Board V (E z) U
  labels : C → Finset U
  col : ∀ z, E z → C
  palette : U → C → Prop
  uses : U → ℕ
  appears : ∀ z e, palette ((board z).label e) (col z e)
  twice : ∀ z v c, ((board z).inc v |>.filter (fun e => col z e = c)).card ≤ 2
  full : ∀ z u, (board z).Full u → uses u = 6 ∧ ¬ palette u z
  terminal : C → U
  distinct : Function.Injective terminal
  colors : ∀ i z, palette (terminal i) z
  five : ∀ i, 5 ≤ uses (terminal i)
  x : C → V
  y : C → V
  xy : ∀ z, x z ≠ y z
  left : C → C
  right : C → C
  lr : ∀ z, left z ≠ right z
  a : ∀ z, (board z).Guard (labels z) (x z) (terminal (left z))
  b : ∀ z, (board z).Guard (labels z) (y z) (terminal (right z))
  J : C → Finset C
  I : C → Finset C
  ports : ∀ z, 2 ≤ (J z).card ∧ 2 ≤ (I z).card
  cleanA : ∀ z p, p ∈ J z → ((board z).slot (terminal (left z)) p).card ≤ 1
  cleanB : ∀ z p, p ∈ I z → ((board z).slot (terminal (right z)) p).card ≤ 1
  extra : ∀ i, uses (terminal i) < 6 → ∃ z, 5 ≤ (J z).card + (I z).card

namespace Scene
variable (D : Scene V U E)
def Trapped := ∀ z, (D.board z).Together (D.labels z) {D.x z,D.y z}

/-- A saturated guard omits exactly the target color. -/
theorem unique {z u} (full : (D.board z).Full u)
    {L v} (a : (D.board z).Guard L v u) (w : C) (miss : ¬ D.palette u w) : z = w := by
  classical
  by_contra ne
  let c := D.col z (a.row 0)
  have has (p) : D.palette u (D.col z (a.row p)) := by
    have := D.appears z (a.row p)
    rwa [a.label] at this
  have m := (D.full z u full).2
  have same (p) : D.col z (a.row p) = c := by
    have k (i) : D.col z (a.row i) ≠ z ∧ D.col z (a.row i) ≠ w :=
      ⟨fun e => m (e ▸ has i),fun e => miss (e ▸ has i)⟩
    exact (show ∀ i j b d : C, i ≠ j → b ≠ i ∧ b ≠ j → d ≠ i ∧ d ≠ j → b = d by decide)
      z w _ _ ne (k p) (k 0)
  have sub : (D.board z).active L v ⊆ ((D.board z).inc v).filter (fun e => D.col z e = c) := by
    intro e he
    rw [a.all] at he
    obtain ⟨p,_,rfl⟩ := mem_image.mp he
    exact mem_filter.mpr ⟨a.touch p,same p⟩
  have k := (card_le_card sub).trans (D.twice z v c)
  rw [a.count] at k
  contradiction

theorem families (trap : D.Trapped) :
    ∃ M : C → Finset U,
      (∀ z, (D.J z).card + (D.I z).card ≤ (M z).card) ∧
      (∀ z, ∀ u ∈ M z, D.uses u = 6 ∧ ∀ c, ¬ D.palette u c ↔ z = c) ∧
      (∀ z w, z ≠ w → Disjoint (M z) (M w)) ∧
      (∀ z i, D.terminal i ∉ M z) := by
  classical
  choose M _ size info using fun z =>
    (D.board z).many_guards (D.a z) (D.b z) (D.xy z) (D.distinct.ne (D.lr z))
      (D.ports z).1 (D.ports z).2 (D.cleanA z) (D.cleanB z) (trap z)
  have both (z) (u) (h : u ∈ M z) :
      D.uses u = 6 ∧ ∀ c, ¬ D.palette u c ↔ z = c := by
    obtain ⟨full,_,_,_,a,_⟩ := info z u h
    obtain ⟨n,m⟩ := D.full z u full
    exact ⟨n,fun c => ⟨D.unique full a c,fun e => e ▸ m⟩⟩
  refine ⟨M,size,both,?_,?_⟩
  · intro z w ne
    refine disjoint_left.mpr (fun u h k => ?_)
    exact ne (((both z u h).2 w).mp (((both w u k).2 w).mpr rfl))
  · intro z i he
    exact (((both z _ he).2 z).mpr rfl) (D.colors i z)


private theorem nat_mul (m n : ℕ) : m • n = m*n := by
  induction m with
  | zero => simp
  | succ m ih => rw [succ_nsmul,ih,Nat.succ_mul]

/-- Either all three terminal selectors are saturated or some board
needs an extra guard. In both cases there are at least 90 rows. -/
theorem rows [Fintype U] (trap : D.Trapped) : 90 ≤ ∑ u, D.uses u := by
  classical
  obtain ⟨M,size,info,dis,away⟩ := D.families trap
  have lo (z) : 4 ≤ (M z).card := by
    have := D.ports z
    have := size z
    omega
  let A := M 0 ∪ M 1 ∪ M 2
  let T := univ.image D.terminal
  have dc : Disjoint (M 0 ∪ M 1) (M 2) :=
    disjoint_union_left.mpr ⟨dis _ _ (by decide),dis _ _ (by decide)⟩
  have ca : A.card = (M 0).card + (M 1).card + (M 2).card := by
    unfold A
    rw [card_union_of_disjoint dc,card_union_of_disjoint (dis 0 1 (by decide))]
  have ct : T.card = 3 := by
    unfold T
    rw [card_image_of_injective _ D.distinct,card_univ]; rfl
  have sep : Disjoint A T := by
    refine disjoint_left.mpr ?_
    intro u hu ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    simp [A,away] at hu
  have lower := sum_le_sum_of_subset (f := D.uses) (subset_univ (A ∪ T))
  rw [sum_union sep] at lower
  have act : ∑ u ∈ A, D.uses u = A.card * 6 := by
    have eq (u) (hu : u ∈ A) : D.uses u = 6 := by
      simp only [A,mem_union] at hu
      rcases hu with (h|h)|h <;> exact (info _ _ h).1
    rw [sum_congr (s₁ := A) rfl eq,sum_const,nat_mul]
  have term (n : ℕ) (h : ∀ i, n ≤ D.uses (D.terminal i)) : 3*n ≤ ∑ u ∈ T, D.uses u := by
    have e := sum_le_sum (s := T) (f := fun _ => n) (g := D.uses) (fun u hu => by
      obtain ⟨i,_,rfl⟩ := mem_image.mp hu
      exact h i)
    simpa [ct,nat_mul] using e
  have l := lo 0
  have m := lo 1
  have n := lo 2
  by_cases h : ∀ i, 6 ≤ D.uses (D.terminal i)
  · have := term 6 h
    omega
  push Not at h
  obtain ⟨i,hi⟩ := h
  obtain ⟨z,hz⟩ := D.extra i hi
  have five := term 5 D.five
  have f := hz.trans (size z)
  rcases (show ∀ c : C, c = 0 ∨ c = 1 ∨ c = 2 from by decide) z with rfl|rfl|rfl <;> omega

theorem order [Fintype U] (trap : D.Trapped) (stationary : ℕ)
    (pairs : 2 * (∑ u, D.uses u) + 3 ≤ 6*stationary)
    (capacity : ∀ u, D.uses u ≤ 6) :
    46 ≤ Fintype.card U + stationary := by
  have total := D.rows trap
  have b := sum_le_sum (s := univ) (fun u _ => capacity u)
  rw [sum_const,card_univ,nat_mul] at b
  omega

#print axioms unique
#print axioms families
#print axioms rows
#print axioms order
end Scene
end TripleSaturated