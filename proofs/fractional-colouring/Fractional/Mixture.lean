import Fractional.Bernoulli
import Fractional.Order

/-!
# From a finite permutation to independent Bernoulli trials

For a fixed v, the set preceding v avoids every A ⊆ V − v with probability
1/(|A|+1). This is also the integral of the Bernoulli avoidance probability s^|A|.
The avoidance indicators span every event on finite subsets, so the two laws
agree. This proof does not condition on a single real-valued rank.
-/

namespace FractionalNine
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {s : ℝ}

theorem harris (l : List V) (hs : s ∈ Set.Icc (0 : ℝ) 1) {f g : Finset V → ℝ}
    (hf : Antitone f) (hg : Antitone g) :
    ber s l f * ber s l g ≤ ber s l (fun t => f t * g t) := by
  induction l generalizing f g with
  | nil => exact le_rfl
  | cons x l ih =>
    let F := fun t => f (insert x t)
    let G := fun t => g (insert x t)
    have hF : Antitone F := fun _ _ h => hf (insert_subset_insert x h)
    have hG : Antitone G := fun _ _ h => hg (insert_subset_insert x h)
    have h1 := ber_mono l hs (f := F) (g := f) (fun t => hf (subset_insert _ _))
    have h2 := ber_mono l hs (f := G) (g := g) (fun t => hg (subset_insert _ _))
    have h3 := mul_nonneg (mul_nonneg hs.1 (sub_nonneg.mpr hs.2))
      (mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2))
    simp only [ber]
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (ih hf hg) hs.1)
      (mul_le_mul_of_nonneg_left (ih hF hG) (sub_nonneg.mpr hs.2)))
    dsimp [F,G] at *
    linarith only [h3]

theorem ber_congr (l : List V) (s : ℝ) {f g : Finset V → ℝ}
    (h : ∀ t ⊆ l.toFinset, f t = g t) : ber s l f = ber s l g := by
  induction l generalizing f g with
  | nil => exact h _ (empty_subset _)
  | cons x l ih =>
    rw [ber,ber]
    rw [List.toFinset_cons] at h
    have h0 : l.toFinset ⊆ insert x l.toFinset := subset_insert _ _
    rw [ih (f := f) (g := g) (fun t ht => h t (ht.trans h0))]
    rw [ih (f := fun t => f (insert x t)) (g := fun t => g (insert x t))
      (fun t ht => h _ (insert_subset_insert x ht))]

private theorem span_avoid {D : Finset V} (P : (Finset V → ℝ) → Prop)
    (zero : P (fun _ => 0)) (avoid : ∀ A ⊆ D, P (fun t => yes (Disjoint A t)))
    (addsub : ∀ a b c, P a → P b → P c → P (fun t => a t + b t - c t))
    (f : Finset V → Prop) (A B K : Finset V) (ha : A ⊆ D) (hb : B ⊆ D) :
    P (fun t => yes (Disjoint A t) * yes (f ((t ∩ B) ∪ K))) := by
  induction B using Finset.induction_on generalizing A K with
  | empty =>
    by_cases hf : f K
    · simpa [yes,hf] using avoid A ha
    · simpa [yes,hf] using zero
  | @insert x B _ ih =>
    have h := insert_subset_iff.mp hb
    have h' := insert_subset_iff.mpr ⟨h.1, ha⟩
    have r := addsub _ _ _ (ih A (insert x K) ha h.2) (ih (insert x A) K h' h.2)
      (ih (insert x A) (insert x K) h' h.2)
    refine Eq.mp (congrArg P ?_) r
    funext t
    by_cases hx : x ∈ t
    · have ht : t ∩ insert x B = insert x (t ∩ B) := by
        ext y
        by_cases hy : y = x <;> simp [hy,hx]
      have he : insert x (t ∩ B) ∪ K = t ∩ B ∪ insert x K := by
        ext y; simp
      simp [ht,he,disjoint_insert_left,hx,yes]
    · have ht : t ∩ insert x B = t ∩ B := by
        ext y
        by_cases hy : y = x <;> simp [hy,hx]
      simp [ht,disjoint_insert_left,hx]

variable [Fintype V] {I : Type} [Fintype I]

def permAvg (μ : Law I) (r : I → V → ℕ) (v : V) (f : Finset V → ℝ) :=
  ∑ i, (μ.mass i : ℝ) * f (early (r i) v)

theorem cast_avg (μ : Law I) (p : I → Prop) [DecidablePred p] :
    (μ.avg (fun i => if p i then (1:ℚ) else 0) : ℝ) =
    ∑ i, (μ.mass i : ℝ) * yes (p i) := by
  unfold Law.avg
  push_cast
  apply sum_congr rfl
  intro i _
  by_cases h : p i <;> simp [h,yes]

theorem mixture (μ : Law I) (r : I → V → ℕ) (v : V)
    (inj : ∀ i, Function.Injective (r i))
    (first : ∀ S : Finset V, v ∉ S →
      μ.avg (fun i => if ∀ x ∈ S, r i v < r i x then (1:ℚ) else 0) = 1/(S.card+1 : ℚ))
    (E : Finset V → Prop) :
    (μ.avg (fun i => if E (early (r i) v) then (1:ℚ) else 0) : ℝ) =
      ∫ s in (0:ℝ)..1, ber s (univ.erase v).toList (fun t => yes (E t)) := by
  let D := univ.erase v
  let l := D.toList
  let P := fun f : Finset V → ℝ =>
    permAvg μ r v f = ∫ s in (0:ℝ)..1, ber s l f
  have zero : P (fun _ => 0) := by simp [P,permAvg,ber_const]
  have avoid : ∀ A ⊆ D, P (fun t => yes (Disjoint A t)) := by
    intro A ha
    have hv : v ∉ A := fun h => (mem_erase.mp (ha h)).1 rfl
    have he (i : I) : Disjoint A (early (r i) v) ↔ ∀ x ∈ A, r i v < r i x := by
      rw [disjoint_left]
      constructor
      · intro h x hx
        have hle : r i v ≤ r i x :=
          le_of_not_gt fun hh => h hx (mem_filter.mpr ⟨mem_univ _,hh⟩)
        exact lt_of_le_of_ne hle (fun heq => hv ((inj i heq).symm ▸ hx))
      · intro h x hx hh
        exact (h x hx).asymm (mem_filter.mp hh).2
    have hp := congrArg (fun z : ℚ => (z:ℝ)) (first A hv)
    rw [cast_avg] at hp
    push_cast at hp
    have hsub : A ⊆ l.toFinset := by simpa [l]
    unfold P permAvg
    simp only [he,ber_avoid l D.nodup_toList _ _ hsub]
    rw [integral_pow]
    simpa using hp
  have addsub : ∀ a b c, P a → P b → P c → P (fun t => a t + b t - c t) := by
    intro a b c ha hb hc
    have hcont : Continuous (fun s => ber s l a + ber s l b) := (ber_cont l a).add (ber_cont l b)
    unfold P at *
    simp only [ber_linear]
    rw [intervalIntegral.integral_sub (hcont.intervalIntegrable _ _)
        ((ber_cont l c).intervalIntegrable _ _),
        intervalIntegral.integral_add ((ber_cont l a).intervalIntegrable _ _)
          ((ber_cont l b).intervalIntegrable _ _), ← ha, ← hb, ← hc]
    simp only [permAvg,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib]
  have h := span_avoid (D := D) P zero avoid addsub E ∅ D ∅ (empty_subset _) (Subset.refl _)
  have ht : yes True = 1 := by simp [yes]
  simp only [disjoint_empty_left,ht,one_mul,union_empty] at h
  have hin (i : I) : early (r i) v ⊆ D := by
    intro x hx
    have he := (mem_filter.mp hx).2
    exact mem_erase.mpr ⟨by rintro rfl; exact lt_irrefl _ he,mem_univ _⟩
  rw [cast_avg]
  unfold P permAvg at h
  refine Eq.trans ?_ (h.trans ?_)
  · apply sum_congr rfl
    intro i _
    simp only [inter_eq_left.mpr (hin i)]
  · congr 1
    funext s
    apply ber_congr
    intro t ht'
    have hsub : t ⊆ D := by simpa [l] using ht'
    rw [inter_eq_left.mpr hsub]
end
end FractionalNine
