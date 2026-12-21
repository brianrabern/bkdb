import Fractional.Bernoulli

/-! # The seven-slot occupation bound

The event of avoiding a slot with at most two contacts has probability at
least s². Disjoint contact sets make each slot independent of all remaining
slots jointly. Replacing each avoidance probability by s² can only decrease
the probability of staying below a fixed occupancy threshold.
-/

namespace FractionalNine
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {s : ℝ}

private def cdf (s : ℝ) : ℕ → ℕ → ℝ
  | 0, k => if k = 0 then 0 else 1
  | _ + 1, 0 => 0
  | n + 1, k + 1 => s^2 * cdf s n (k+1) + (1 - s^2) * cdf s n k

private theorem cdf_zero (s : ℝ) (n : ℕ) : cdf s n 0 = 0 := by
  cases n <;> simp [cdf]

private theorem cdf_mono (hs : s ∈ Set.Icc (0:ℝ) 1) (n k : ℕ) :
    cdf s n k ≤ cdf s n (k+1) := by
  have h : 0 ≤ 1 - s^2 := by nlinarith [hs.1,hs.2]
  induction n generalizing k with
  | zero => cases k <;> simp [cdf]
  | succ n ih =>
    cases k with
    | zero =>
      simp only [cdf_zero,cdf]
      have t := ih 0
      rw [cdf_zero] at t
      simpa [cdf_zero] using mul_nonneg (sq_nonneg s) t
    | succ k =>
      rw [cdf,cdf]
      exact add_le_add (mul_le_mul_of_nonneg_left (ih _) (sq_nonneg _))
        (mul_le_mul_of_nonneg_left (ih _) h)

private theorem cdf_seven (s : ℝ) : cdf s 7 4 = tailProb s := by
  rw [tail_expand]
  norm_num [cdf]
  ring

private def fewer (N : V → Finset V) (B : Finset V) (k : ℕ) (t : Finset V) :=
  yes ((B.filter (fun z => ¬ Disjoint (N z) t)).card < k)

private theorem slot_free {N : V → Finset V} {z : V} {B : Finset V} (k : ℕ)
    (hd : ∀ w ∈ B, Disjoint (N z) (N w)) (x : V) :
    (∀ t, yes (Disjoint (N z) (insert x t)) = yes (Disjoint (N z) t)) ∨
      (∀ t, fewer N B k (insert x t) = fewer N B k t) := by
  by_cases hx : x ∈ N z
  · right
    intro t
    have h : B.filter (fun w => ¬ Disjoint (N w) (insert x t)) =
        B.filter (fun w => ¬ Disjoint (N w) t) := by
      refine filter_congr fun w hw => ?_
      have hn := disjoint_left.mp (hd w hw) hx
      simp [disjoint_insert_right, hn]
    unfold fewer
    rw [h]
  · left
    intro t
    simp [disjoint_insert_right,hx]

private theorem split_slot {z : V} {B : Finset V} (hz : z ∉ B) (N : V → Finset V) (k : ℕ) :
    fewer N (insert z B) (k+1) = fun t =>
      yes (Disjoint (N z) t) * fewer N B (k+1) t + fewer N B k t -
      yes (Disjoint (N z) t) * fewer N B k t := by
  funext t
  by_cases h : Disjoint (N z) t
  · simp [fewer, filter_insert, h, yes]; split_ifs <;> norm_num
  · have e : z ∉ B.filter (fun w => ¬ Disjoint (N w) t) :=
      fun hm => hz (mem_filter.mp hm).1
    simp [fewer,filter_insert,h,yes,card_insert_of_notMem e]

private theorem step_bound {u v a b p : ℝ} (_hs : s ∈ Set.Icc (0:ℝ) 1)
    (hp : s^2 ≤ p) (hp' : p ≤ 1) (ab : b ≤ a) (hu : a ≤ u) (hv : b ≤ v) :
    s^2 * a + (1-s^2) * b ≤ p*u + v - p*v := by
  have h : 0 ≤ p := le_trans (sq_nonneg s) hp
  nlinarith only [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr ab),
    mul_nonneg h (sub_nonneg.mpr hu), mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr hv)]

private theorem fewer_lower (hs : s ∈ Set.Icc (0:ℝ) 1)
    (l : List V) (hl : l.Nodup) (B : Finset V) (N : V → Finset V) (k : ℕ)
    (hn : ∀ z ∈ B, N z ⊆ l.toFinset ∧ (N z).card ≤ 2)
    (hd : ∀ z ∈ B, ∀ w ∈ B, z ≠ w → Disjoint (N z) (N w)) :
    cdf s B.card k ≤ ber s l (fewer N B k) := by
  induction B using Finset.induction_on generalizing k with
  | empty =>
    have t : fewer N ∅ k = fun _ => yes (0 < k) := by funext; simp [fewer]
    rw [t,ber_const]
    cases k <;> simp [cdf,yes]
  | @insert z B hz ih =>
    have i := ih (hn := fun w hw => hn w (mem_insert_of_mem hw))
      (hd := fun w hw x hx => hd w (mem_insert_of_mem hw) x (mem_insert_of_mem hx))
    cases k with
    | zero =>
      simp [cdf_zero,show fewer N (insert z B) 0 = (fun _ => 0) by funext; simp [fewer,yes],ber_const]
    | succ k =>
      have d : ∀ w ∈ B, Disjoint (N z) (N w) := fun w hw =>
        hd z (mem_insert_self ..) w (mem_insert_of_mem hw) (fun e => hz (e.symm ▸ hw))
      obtain ⟨sub,sz⟩ := hn z (mem_insert_self ..)
      have factor (j : ℕ) :
          ber s l (fun t => yes (Disjoint (N z) t) * fewer N B j t) =
          s^(N z).card * ber s l (fewer N B j) := by
        rw [ber_indep l s (fun t => yes (Disjoint (N z) t)) (fewer N B j)
          (slot_free j d),ber_avoid l hl s _ sub]
      rw [card_insert_of_notMem hz,cdf,split_slot hz,ber_linear l s
          (fun t => yes (Disjoint (N z) t) * fewer N B (k+1) t) (fewer N B k)
          (fun t => yes (Disjoint (N z) t) * fewer N B k t),factor,factor]
      exact step_bound hs (pow_le_pow_of_le_one hs.1 hs.2 sz)
        (pow_le_one₀ hs.1 hs.2) (cdf_mono hs _ _) (i (k+1)) (i k)

/-- At most three of the seven slots are occupied, with probability at least
the exact binomial tail used in the degree-nine certificate. -/
theorem tail_lower (hs : s ∈ Set.Icc (0:ℝ) 1)
    (l : List V) (hl : l.Nodup) (B : Finset V) (N : V → Finset V)
    (hb : B.card = 7) (hn : ∀ z ∈ B, N z ⊆ l.toFinset ∧ (N z).card ≤ 2)
    (hd : ∀ z ∈ B, ∀ w ∈ B, z ≠ w → Disjoint (N z) (N w)) :
    tailProb s ≤ ber s l (fun t => yes ((B.filter (fun z => ¬ Disjoint (N z) t)).card ≤ 3)) := by
  have h := fewer_lower hs l hl B N 4 hn hd
  rw [hb, cdf_seven] at h
  refine h.trans_eq (congrArg (ber s l) ?_)
  funext t
  unfold fewer
  rw [show 4 = 3 + 1 by decide, Nat.lt_succ_iff]

end
end FractionalNine
