import BoundaryTriangle

/-! # A test of a single colour on the boundary -/
namespace ThreeEdges.Boundary
open Function Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest ThreeEdges.Fours ThreeEdges.Bits
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D S L P Q R : Finset V} {x y z : V}
local notation "Hh" => hi G S
local notation "Ll" => lo G S

variable {A B U T H : Finset V} {v : V} {w : V → ℤ}
    {c d f : V → ℕ} {a b : ℕ}

namespace Score

abbrev Form (V : Type) := ℤ × (V → ℤ)

def read (R : Finset V) (F : Form V) (c : V → ℕ) (a : ℕ) :=
  F.1 + ∑ v ∈ R, if c v = a then F.2 v else 0

def Bit (n : ℤ) := n = 0 ∨ n = 1

variable {F J : Form V} {I : Type}

omit [DecidableEq V] in
theorem subtract (R : Finset V) (F J : Form V) (c : V → ℕ) (a : ℕ) :
    read R (F - J) c a = read R F c a - read R J c a := by
  simp only [read,Prod.fst_sub,Prod.snd_sub,Pi.sub_apply]
  rw [add_sub_add_comm,← sum_sub_distrib]
  congr 1
  exact sum_congr rfl fun i _ => by split <;> simp

omit [DecidableEq V] in
theorem blend (R : Finset V) (F : V → Form V) (c : V → ℕ) (a : ℕ)
    (U : Finset V) (w : V → ℤ) :
    read R (∑ v ∈ U, w v • F v) c a = ∑ v ∈ U, w v * read R (F v) c a := by
  simp only [read,Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul,mul_add,sum_add_distrib,mul_sum,mul_ite,mul_zero]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  split <;> simp_all

omit [DecidableEq V] in
theorem total (R : Finset V) (F : Form V) (h : ∀ x ∈ R, c x < 4) :
    ∑ a ∈ range 4, read R F c a = 4 * F.1 + ∑ x ∈ R, F.2 x := by
  unfold read
  rw [sum_add_distrib,sum_comm (s := range 4) (t := R)]
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat]
  congr 1
  apply sum_congr rfl
  intro i j
  simp [h i j]

def Inherits (R : Finset V) (g : I → V → ℕ) (c : V → ℕ) :=
  ∀ (F : Form V) (a : ℕ), a < 4 → (∀ i, Bit (read R F (g i) a)) → Bit (read R F c a)

omit [DecidableEq V] in
theorem Inherits.equal {g : I → V → ℕ} (t : Inherits R g c) (l : a < 4)
    (h : ∀ i, read R F (g i) a = read R J (g i) a) :
    read R F c a = read R J c a := by
  have s := t (F - J) a l (fun i => .inl (by rw [subtract,h i,sub_self]))
  have u := t (J - F) a l (fun i => .inl (by rw [subtract,h i,sub_self]))
  rw [subtract] at s u
  unfold Bit at *
  omega

end Score
end ThreeEdges.Boundary
