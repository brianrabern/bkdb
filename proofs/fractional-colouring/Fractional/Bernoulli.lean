import Fractional.Event

/-! # Bernoulli subsets, Harris correlation, and the random-order mixture -/

namespace FractionalNine
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {s : ℝ}

def yes (p : Prop) : ℝ := if p then 1 else 0

theorem yes_nonneg (p : Prop) : 0 ≤ yes p := by unfold yes; split <;> norm_num

theorem yes_mono {p q : Prop} (h : p → q) : yes p ≤ yes q := by
  by_cases hp : p
  · simp [yes,hp,h hp]
  · simpa [yes,hp] using yes_nonneg q

theorem yes_and (p q : Prop) : yes (p ∧ q) = yes p * yes q := by
  by_cases hp : p <;> simp [yes,hp]

/-- Every listed vertex enters the set independently with probability 1−s. -/
def ber (s : ℝ) : List V → (Finset V → ℝ) → ℝ
  | [], f => f ∅
  | x :: l, f => s * ber s l f + (1-s) * ber s l (fun t => f (insert x t))

variable (l : List V)

theorem ber_cont (f : Finset V → ℝ) : Continuous (fun s => ber s l f) := by
  induction l generalizing f with
  | nil => exact continuous_const
  | cons x l ih =>
    simp only [ber]
    exact (continuous_id.mul (ih f)).add
      ((continuous_const.sub continuous_id).mul (ih _))

theorem ber_linear (s : ℝ) (f g h : Finset V → ℝ) :
    ber s l (fun t => f t + g t - h t) = ber s l f + ber s l g - ber s l h := by
  induction l generalizing f g h with
  | nil => rfl
  | cons x l ih =>
    simp only [ber]
    rw [ih, ih]
    ring

theorem ber_const (s a : ℝ) : ber s l (fun _ => a) = a := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [ber, ih]; ring

theorem ber_mono (hs : s ∈ Set.Icc (0 : ℝ) 1) {f g : Finset V → ℝ}
    (h : ∀ t, f t ≤ g t) : ber s l f ≤ ber s l g := by
  induction l generalizing f g with
  | nil => exact h _
  | cons x l ih =>
    exact add_le_add (mul_le_mul_of_nonneg_left (ih h) hs.1)
      (mul_le_mul_of_nonneg_left (ih (fun t => h (insert x t))) (sub_nonneg.mpr hs.2))

theorem ber_nonneg (hs : s ∈ Set.Icc (0 : ℝ) 1) {f : Finset V → ℝ}
    (h : ∀ t, 0 ≤ f t) : 0 ≤ ber s l f :=
  (ber_const l s 0).ge.trans (ber_mono l hs h)

theorem ber_avoid (hl : l.Nodup) (s : ℝ) (A : Finset V) (ha : A ⊆ l.toFinset) :
    ber s l (fun t => yes (Disjoint A t)) = s^A.card := by
  suffices ber s l (fun t => yes (Disjoint A t)) = s^(l.toFinset ∩ A).card by
    rwa [inter_eq_right.mpr ha] at this
  clear ha
  induction l with
  | nil => simp [ber, yes]
  | cons x l ih =>
    have h := List.nodup_cons.mp hl
    rw [ber, List.toFinset_cons]
    by_cases hx : x ∈ A
    · have he : insert x l.toFinset ∩ A = insert x (l.toFinset ∩ A) := by
        ext y
        by_cases hy : y = x <;> simp [hy,hx]
      have hz : (fun t => yes (Disjoint A (insert x t))) = fun _ => 0 := by
        funext t
        simp [disjoint_insert_right,hx,yes]
      rw [he,card_insert_of_notMem (by simp [h.1]), hz,ber_const,ih h.2,pow_succ']
      ring
    · have he : insert x l.toFinset ∩ A = l.toFinset ∩ A := by
        ext y
        by_cases hy : y = x <;> simp [hy,hx]
      simp only [he,disjoint_insert_right,hx,not_false_eq_true,true_and,ih h.2]
      ring

theorem ber_indep (s : ℝ) (f g : Finset V → ℝ)
    (h : ∀ x, (∀ t, f (insert x t) = f t) ∨ (∀ t, g (insert x t) = g t)) :
    ber s l (fun t => f t * g t) = ber s l f * ber s l g := by
  induction l generalizing f g with
  | nil => rfl
  | cons x l ih =>
    have h' : ∀ y, (∀ t, f (insert x (insert y t)) = f (insert x t)) ∨
        (∀ t, g (insert x (insert y t)) = g (insert x t)) := by
      intro y
      rcases h y with hy|hy
      · exact .inl fun t => by rw [insert_comm,hy]
      · exact .inr fun t => by rw [insert_comm,hy]
    simp only [ber]
    rw [ih f g h, ih (fun t => f (insert x t)) (fun t => g (insert x t)) h']
    rcases h x with hx|hx <;> simp only [hx] <;> ring
