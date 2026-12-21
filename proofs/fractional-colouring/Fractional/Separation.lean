import Fractional.Sampling

/-!
# Finite rational separation for independent transversals

Eliminating a coordinate keeps the rows that vanish there and the two-point
mixtures of opposite signs that cancel it. A separator of the smaller system
can be extended by a rational coefficient strictly between the lower and upper
bounds. Clearing denominators at the end permits integral test weights.
-/

namespace FractionalNine
namespace RationalSeparation

open Finset
open scoped Classical
noncomputable section

variable {I J V : Type} [Fintype I] [Fintype J]

def atom (x : I) : Law I where
  mass i := if x = i then 1 else 0
  pos _ := by split <;> norm_num
  total := by simp

theorem atom_avg (i : I) (f : I → ℚ) : (atom i).avg f = f i := by
  simp [Law.avg, atom, ite_mul]

def pair (i j : I) (a b : ℚ) (ha : 0 < a) (hb : b < 0) : Law I where
  mass k := ((-b)*(atom i).mass k + a*(atom j).mass k)/(a-b)
  pos _ := div_nonneg (add_nonneg (mul_nonneg (neg_nonneg.mpr hb.le) ((atom i).pos _))
    (mul_nonneg ha.le ((atom j).pos _))) (sub_nonneg.mpr (hb.le.trans ha.le))
  total := by
    rw [← sum_div, sum_add_distrib, ← mul_sum, ← mul_sum, Law.total, Law.total]
    rw [mul_one,mul_one,add_comm,← sub_eq_add_neg]
    exact div_self (sub_pos.mpr (hb.trans ha)).ne'

theorem pair_avg (i j : I) (a b : ℚ) (ha : 0 < a) (hb : b < 0) (f : I → ℚ) :
    (pair i j a b ha hb).avg f = ((-b)*f i + a*f j)/(a-b) := by
  change (∑ k, ((-b)*(atom i).mass k + a*(atom j).mass k)/(a-b)*f k) = _
  simp only [div_mul_eq_mul_div, add_mul, mul_assoc, ← sum_div,
    sum_add_distrib, ← mul_sum]
  change ((-b)*(atom i).avg f + a*(atom j).avg f)/(a-b) = _
  rw [atom_avg,atom_avg]

def flatten (μ : Law J) (p : J → Law I) : Law I where
  mass i := μ.avg (fun j => (p j).mass i)
  pos _ := μ.lo (fun j => (p j).pos _)
  total := by
    rw [← Law.sum μ univ (fun j => (p j).mass)]
    simp only [Law.total,Law.const]

theorem flatten_avg (μ : Law J) (p : J → Law I) (f : I → ℚ) :
    (flatten μ p).avg f = μ.avg (fun j => (p j).avg f) := by
  simp only [Law.avg,flatten,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

omit [Fintype I] in
/-- A strict rational interval specified by finitely many lower and upper bounds. -/
theorem between (A B : Finset I) (r : I → ℚ)
    (h : ∀ i ∈ A, ∀ j ∈ B, r i < r j) :
    ∃ t : ℚ, (∀ i ∈ A, r i < t) ∧ ∀ j ∈ B, t < r j := by
  rcases A.eq_empty_or_nonempty with rfl | ha
  · rcases B.eq_empty_or_nonempty with rfl | hb
    · exact ⟨0,by simp⟩
    obtain ⟨j, _, hj⟩ := B.exists_min_image r hb
    exact ⟨r j - 1, by simp, fun k hk => lt_of_lt_of_le (by linarith) (hj k hk)⟩
  obtain ⟨i, hi, hmax⟩ := A.exists_max_image r ha
  rcases B.eq_empty_or_nonempty with rfl | hb
  · exact ⟨r i + 1, fun k hk => lt_of_le_of_lt (hmax k hk) (by linarith), by simp⟩
  obtain ⟨j,hj,hmin⟩ := B.exists_min_image r hb
  obtain ⟨t,ht,ht'⟩ := exists_between (h i hi j hj)
  exact ⟨t,fun k hk => (hmax k hk).trans_lt ht, fun k hk => ht'.trans_le (hmin k hk)⟩

abbrev Row (f : I → ℚ) :=
  {i // f i = 0} ⊕ ({i // 0 < f i} × {i // f i < 0})

def cancel (f : I → ℚ) : Row f → Law I
  | .inl i => atom i.val
  | .inr (i,j) => pair i.val j.val (f i.val) (f j.val) i.property j.property

theorem cancel_zero (f : I → ℚ) (u : Row f) : (cancel f u).avg f = 0 := by
  rcases u with i|⟨i,j⟩
  · rw [cancel,atom_avg,i.property]
  · rw [cancel,pair_avg]
    ring

theorem extend (f g : I → ℚ) (h : ∀ u, 0 < (cancel f u).avg g) :
    ∃ t, ∀ i, 0 < g i + t*f i := by
  let A := univ.filter (fun i => 0 < f i)
  let B := univ.filter (fun i => f i < 0)
  let r := fun i => -g i/f i
  have hs : ∀ i ∈ A, ∀ j ∈ B, r i < r j := by
    intro i hi j hj
    have hip := (mem_filter.mp hi).2
    have hjn := (mem_filter.mp hj).2
    have hm := h (.inr (⟨i,hip⟩,⟨j,hjn⟩))
    rw [cancel,pair_avg] at hm
    have hnum := (lt_div_iff₀ (sub_pos.mpr (hjn.trans hip))).mp hm
    unfold r
    rw [div_lt_iff₀ hip, div_mul_eq_mul_div, lt_div_iff_of_neg hjn]
    linarith only [hnum]
  obtain ⟨t,ht,ht'⟩ := between A B r hs
  refine ⟨t,fun i => ?_⟩
  rcases lt_trichotomy (f i) 0 with hn|hz|hp
  · have := (lt_div_iff_of_neg hn).mp (ht' i (mem_filter.mpr ⟨mem_univ i,hn⟩))
    linarith
  · have hm := h (.inl ⟨i,hz⟩)
    rw [cancel,atom_avg] at hm
    simpa [hz] using hm
  · have := (div_lt_iff₀ hp).mp (ht i (mem_filter.mpr ⟨mem_univ i,hp⟩))
    linarith

variable [DecidableEq V]

theorem alternative (U : Finset V) (x : I → V → ℚ) :
    (∃ μ : Law I, ∀ v ∈ U, μ.avg (fun i => x i v) = 0) ∨
    (∃ w : V → ℚ, ∀ i, 0 < ∑ v ∈ U, w v * x i v) := by
  induction U using Finset.induction_on generalizing I with
  | empty =>
    by_cases h : Nonempty I
    · exact .inl ⟨atom h.some,by simp⟩
    · exact .inr ⟨fun _ => 0, fun i => (h ⟨i⟩).elim⟩
  | @insert v U hv ih =>
    let f := fun i => x i v
    let y := fun (j : Row f) (u : V) => (cancel f j).avg (fun i => x i u)
    rcases ih y with ⟨μ,hμ⟩ | ⟨w,hw⟩
    · left
      refine ⟨flatten μ (cancel f), ?_⟩
      intro u hu
      rw [flatten_avg]
      rcases mem_insert.mp hu with rfl | h
      · change μ.avg (fun j => (cancel f j).avg f) = 0
        simp only [cancel_zero,Law.const]
      · exact hμ u h
    right
    let g := fun i => ∑ u ∈ U, w u * x i u
    have hpos (j : Row f) : 0 < (cancel f j).avg g := by
      unfold g
      rw [Law.sum (cancel f j) U (fun i u => w u * x i u)]
      simp only [Law.scale]
      exact hw j
    obtain ⟨t,ht⟩ := extend f g hpos
    refine ⟨fun u => if u = v then t else w u,fun i => ?_⟩
    simp only [sum_insert hv, ↓reduceIte]
    rw [add_comm]
    have hh : (∑ u ∈ U, (if u = v then t else w u) * x i u) = g i := by
      refine sum_congr rfl fun u hu => ?_
      rw [ite_eq_right (show u ≠ v from fun e => hv (e ▸ hu))]
    rw [hh]
    exact ht i

theorem scale_integer (U : Finset V) (w : V → ℚ) :
    ∃ (D : ℚ) (z : V → ℤ), 0 < D ∧
      (∀ v ∈ U, (z v : ℚ) = D*w v) ∧ (∀ v ∉ U, z v = 0) := by
  let den := fun v => ((w v).den : ℤ)
  let D := ∏ v ∈ U, den v
  let z := fun v => if v ∈ U then (∏ u ∈ U.erase v, den u)*(w v).num else 0
  have hD : 0 < D := prod_pos fun i _ => by
    unfold den
    exact_mod_cast (w i).den_pos
  refine ⟨D,z,by exact_mod_cast hD,?_,fun v hv => ite_eq_right hv⟩
  intro v hv
  unfold z D
  rw [ite_eq_left hv,← prod_erase_mul U den hv,Int.cast_mul,Int.cast_mul,mul_assoc]
  congr 1
  unfold den
  rw [Int.cast_natCast,mul_comm,Rat.mul_den_eq_num]

theorem no_separator (T : Finset (Finset V)) (U : Finset V)
    (h : ∀ w : V → ℤ, ∃ S ∈ T, ∑ v ∈ U, w v ≤ 4 * ∑ v ∈ S, w v)
    (w : V → ℚ) :
    ∃ S ∈ T, (∑ v ∈ U, w v * (1 - 4*bit S v)) ≤ 0 := by
  obtain ⟨D,z,hD,hz,hz'⟩ := scale_integer U w
  obtain ⟨S,hS,hh⟩ := h z
  have hi : (∑ v ∈ U, (z v : ℚ)) ≤ 4 * ∑ v ∈ S, (z v : ℚ) := by exact_mod_cast hh
  have he : (∑ v ∈ S, (z v : ℚ)) = ∑ v ∈ U, (z v : ℚ)*bit S v := by
    have ha : ∀ v, (z v : ℚ)*bit S v = if v ∈ S then (z v : ℚ) else 0 :=
      fun v => by unfold bit; split <;> simp
    simp only [ha,sum_ite_mem]
    symm
    refine sum_subset inter_subset_right ?_
    intro v hv h
    rw [hz' v (fun h' => h (mem_inter.mpr ⟨h',hv⟩)),Int.cast_zero]
  rw [he] at hi
  refine ⟨S,hS,le_of_mul_le_mul_left ?_ hD⟩
  rw [mul_zero,mul_sum]
  calc
    _ = ∑ v ∈ U, ((z v : ℚ) - 4*((z v : ℚ)*bit S v)) := by
      refine sum_congr rfl fun v hv => ?_
      rw [hz v hv]
      ring
    _ ≤ _ := by rw [sum_sub_distrib, ← mul_sum]; exact sub_nonpos.mpr hi

end
end RationalSeparation

open Finset

/-- Integral weighted transversals imply a finite rational law with
uniform inclusion probabilities on the prescribed vertex set. -/
theorem law_of_weight {V : Type} [DecidableEq V] (T : Finset (Finset V)) (U : Finset V)
    (h : ∀ w : V → ℤ, ∃ S ∈ T, ∑ v ∈ U, w v ≤ 4 * ∑ v ∈ S, w v) :
    ∃ (I : Type) (_ : Fintype I) (μ : Law I) (S : I → Finset V),
      (∀ i, S i ∈ T) ∧ ∀ v ∈ U, μ.avg (fun i => bit (S i) v) = 1/4 := by
  let x := fun (i : ↥T) (v : V) => 1 - 4 * bit i.val v
  rcases RationalSeparation.alternative U x with ⟨μ,hμ⟩ | ⟨w,hw⟩
  · refine ⟨↥T,inferInstance,μ,Subtype.val,fun i => i.property,?_⟩
    intro v hv
    have he := hμ v hv
    have ha : (fun i : ↥T => x i v + 4*bit i.val v) = fun _ => 1 := by
      funext i
      exact sub_add_cancel _ _
    have hb := congrArg μ.avg ha
    rw [Law.add,Law.scale,Law.const,he] at hb
    linarith only [hb]
  · obtain ⟨S,hS,hs⟩ := RationalSeparation.no_separator T U h w
    exact (not_lt.mpr hs (hw ⟨S,hS⟩)).elim

end FractionalNine
