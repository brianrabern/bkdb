import BoundaryCertificate

/-! # Three changes that separately destroy extension restore it together -/
namespace ThreeEdges.Boundary
open Function Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest ThreeEdges.Fours ThreeEdges.Bits
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D S L P Q R : Finset V} {x y z : V}
local notation "Hh" => hi G S
local notation "Ll" => lo G S

variable {A B U T H : Finset V} {v : V} {w : V → ℤ}
    {c d f : V → ℕ} {a b : ℕ}

def together (T : Finset V) (c d : V → ℕ) (v : V) := if v ∈ T then d v else c v

def Uses (c d : V → ℕ) (x : V) (a : ℕ) := c x = a ∨ d x = a

namespace Score

theorem add_moves (R T : Finset V) (F : Form V) (c d : V → ℕ) (a : ℕ) :
    read R F (together T c d) a - read R F c a =
      ∑ x ∈ T, (read R F (update c x (d x)) a - read R F c a) := by
  let g (f : V → ℕ) (x : V) := if f x = a then F.2 x else 0
  have eq (f) : read R F f a - read R F c a = ∑ v ∈ R, (g f v - g c v) := by
    rw [sum_sub_distrib]
    exact add_sub_add_left_eq_sub _ _ _
  simp only [eq]
  rw [sum_comm (s := T)]
  apply sum_congr rfl
  intro v _
  by_cases h : v ∈ T
  · rw [sum_eq_single_of_mem v h]
    · simp [g,together,h]
    intro x _ n
    simp [g,update_of_ne n.symm]
  rw [sum_eq_zero]
  · simp [g,together,h]
  intro x i
  simp [g,update_of_ne (show v ≠ x by rintro rfl; contradiction)]

omit [DecidableEq V] in
theorem overshoot (s : T.card = 3) (f : V → ℤ) (n : ℤ) (k : ¬Bit n)
    (h : ∀ x ∈ T, Bit (f x)) : ¬Bit (n + ∑ x ∈ T, (f x - n)) := by
  have l : (0 : ℤ) ≤ ∑ x ∈ T, f x := sum_nonneg fun x i => by rcases h x i with r|r <;> omega
  have u : (∑ x ∈ T, f x) ≤ ∑ _x ∈ T, (1 : ℤ) :=
    sum_le_sum fun x i => by rcases h x i with r|r <;> omega
  simp only [sum_sub_distrib,sum_const,s,nsmul_eq_mul,Nat.cast_ofNat] at u ⊢
  unfold Bit at *
  omega

theorem three_moves (p : Piece G R P) (hc : ∀ x ∈ R, c x < 4)
    (sol : ListCol G P (palette G R c)) (s : T.card = 3) (hd : ∀ x ∈ T, d x < 4)
    (bad : ∀ x ∈ T, ¬ListCol G P (palette G R (update c x (d x)))) :
    ListCol G P (palette G R (together T c d)) ∧ ∃ a < 4, ∀ x ∈ T, Uses c d x a := by
  obtain ⟨F,a,l,n,k⟩ := single_colour p hc sol
  have h (x) (i : x ∈ T) : Bit (read R F (update c x (d x)) a) := by
    refine k _ (fun y j => ?_) (bad x i)
    by_cases t : y = x
    · subst y; simpa using hd _ i
    rw [update_of_ne t]; exact hc _ j
  constructor
  · by_contra fail
    have u := k _ (fun y j => by unfold together; split; exact hd _ ‹_›; exact hc _ j) fail
    have eq := add_moves R T F c d a
    have b := overshoot s (fun x => read R F (update c x (d x)) a) _ n h
    rw [← eq] at b
    rw [show read R F c a + (read R F (together T c d) a - read R F c a) = read R F (together T c d) a by ring] at b
    exact b u
  refine ⟨a,l,fun x i => ?_⟩
  by_contra no
  unfold Uses at no
  push Not at no
  have eq : read R F (update c x (d x)) a = read R F c a := by
    unfold read
    congr 1
    apply sum_congr rfl
    intro y _
    by_cases t : y = x
    · subst y; simp [no]
    rw [update_of_ne t]
  exact n (eq ▸ h x i)

#print axioms three_moves
end Score
end ThreeEdges.Boundary
