import Fractional.Sampling
open Finset
open scoped Classical
noncomputable section
namespace FractionalNine

variable {I : Type} [Fintype I] (μ : Law I)
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

def Law.splitAt (q : ℚ) (hq : 0 ≤ q) (hq' : q ≤ 1) : Law (I ⊕ I) where
  mass := Sum.elim (fun i => q * μ.mass i) (fun i => (1-q) * μ.mass i)
  pos := by
    rintro (i|i)
    · exact mul_nonneg hq (μ.pos i)
    · exact mul_nonneg (sub_nonneg.mpr hq') (μ.pos i)
  total := by
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← mul_sum, μ.total]
    ring

theorem Law.split_avg (q : ℚ) (hq : 0 ≤ q) (hq' : q ≤ 1) (f : I ⊕ I → ℚ) :
    (μ.splitAt q hq hq').avg f =
      q * μ.avg (fun i => f (.inl i)) + (1-q) * μ.avg (fun i => f (.inr i)) := by
  simp only [Law.avg, Law.splitAt, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    mul_assoc, ← mul_sum]


omit [DecidableRel G.Adj] in
lemma Good.erase {T : Finset V} (ht : Good G T) (v : V) : Good G (T.erase v) := by
  refine ⟨fun w hw => ht.outside w (mem_of_mem_erase hw), ?_, ?_⟩
  · exact Set.Pairwise.mono (show (↑(T.erase v) : Set V) ⊆ T from
      fun _ hw => mem_of_mem_erase hw) ht.stable
  · intro B hb
    apply (ht.space B hb).trans
    apply card_le_card
    intro x hx
    obtain ⟨hx,h⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx,fun w hw => h w (mem_of_mem_erase hw)⟩

theorem rate_interval (k : ℕ) : 1/10 ≤ rate k ∧ rate k ≤ link := by
  unfold rate
  split <;> decide +kernel

/-- Successively split each atom between keeping and deleting a vertex. -/
theorem thin (deg : ∀ v, G.degree v ≤ 9) (seed : RankSelection G) (U : Finset V) :
    ∃ (I : Type) (_ : Fintype I) (μ : Law I) (T : I → Finset V),
      (∀ i, Good G (T i)) ∧ ∀ v, Outside G v →
        rate (blockCount G v) ≤ μ.avg (fun i => bit (T i) v) ∧
        (v ∈ U → μ.avg (fun i => bit (T i) v) = rate (blockCount G v)) := by
  induction U using Finset.induction_on with
  | empty =>
    obtain ⟨I, iI, ν, T, hT, ht⟩ := seed
    refine ⟨I, iI, ν, T, hT, fun v hv => ⟨?_,by simp⟩⟩
    have hc : blockCount G v ≤ 9 := by
      apply (card_filter_le _ _).trans
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      exact deg v
    exact Rat.cast_le.mp ((rate_le_integral _ hc).trans (ht v hv))
  | @insert x U _ ih =>
    obtain ⟨J, iJ, ν, S, hS, hs⟩ := ih
    by_cases hx : Outside G x
    · let a := rate (blockCount G x)
      let m := ν.avg (fun i => bit (S i) x)
      have hm : a ≤ m := (hs x hx).1
      have ha : 0 < a := lt_of_lt_of_le (by norm_num) (rate_interval _).1
      have hm' := ha.trans_le hm
      let q := a/m
      have hq : 0 ≤ q := (div_pos ha hm').le
      have hq' : q ≤ 1 := (div_le_one hm').mpr hm
      let T : J ⊕ J → Finset V := Sum.elim S (fun j => (S j).erase x)
      refine ⟨J ⊕ J, inferInstance, ν.splitAt q hq hq', T, ?_, ?_⟩
      · rintro (j|j)
        · exact hS j
        · exact (hS j).erase x
      intro v hv
      rw [Law.split_avg]
      by_cases hvx : v = x
      · subst v
        have h0 : (fun i => bit (T (.inr i)) x) = fun _ => 0 := by
          funext i
          simp [T, bit]
        rw [h0, Law.const, mul_zero, add_zero]
        have hmul : q * m = a := div_mul_cancel₀ a hm'.ne'
        exact ⟨hmul.ge,fun _ => hmul⟩
      · have h0 : (fun i => bit (T (.inr i)) v) = fun i => bit (S i) v := by
          funext i
          simp [T, bit, hvx]
        rw [h0]
        have he : ∀ b : ℚ, q*b + (1-q)*b = b := by intro b; ring
        simp only [T, Sum.elim_inl, he]
        exact ⟨(hs v hv).1, fun h => (hs v hv).2 ((mem_insert.mp h).resolve_left hvx)⟩
    · refine ⟨J, iJ, ν, S, hS, fun v hv => ⟨(hs v hv).1, fun h => (hs v hv).2 ?_⟩⟩
      exact (mem_insert.mp h).resolve_left (by rintro rfl; contradiction)

/-- Average the pointwise lower bounds for free vertices. -/
theorem rates_of_selection (deg : ∀ v, G.degree v ≤ 9) (sep : Separated G)
    (seed : RankSelection G)
    (finish : ∀ T, Good G T → ∃ p, Completion G T p) :
    ∃ p, Rates G p := by
  obtain ⟨J, iJ, ν, T, ht, hq⟩ := thin deg seed univ
  choose p hp using fun i => finish (T i) (ht i)
  let q := fun v => ν.avg (fun i => p i v)
  have hout : ∀ v, Outside G v → q v = rate (blockCount G v) := by
    intro v hv
    have he : (fun i => p i v) = (fun i => bit (T i) v) :=
      funext fun i => (hp i).outer v hv
    exact (congrArg ν.avg he).trans ((hq v hv).2 (mem_univ v))
  have hlo : ∀ B, G.IsNClique 8 B → ∀ v ∈ B, ∀ n : ℕ, (publicNbr G v).card ≤ n →
      1 ≤ 8*q v + n*link := by
    intro B hb v hv n hn
    have h := ν.lo (f := fun i => 8*p i v + ∑ u ∈ publicNbr G v, bit (T i) u)
      (fun i => (hp i).lower B hb v hv)
    rw [Law.add, Law.scale, Law.sum _ _ (fun i => bit (T i))] at h
    apply h.trans
    apply add_le_add le_rfl
    calc
      _ ≤ ∑ _u ∈ publicNbr G v, link := by
        apply sum_le_sum
        intro u hu
        rw [(hq u (mem_filter.mp hu).2).2 (mem_univ u)]
        exact (rate_interval _).2
      _ = (publicNbr G v).card * link := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by decide +kernel)
  refine ⟨q, ν.mix (p := p) (fun i => (hp i).cover), ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    by_cases ho : Outside G v
    · rw [hout v ho]
      exact le_trans (by decide +kernel : floorRate ≤ 1/10) (rate_interval _).1
    unfold Outside at ho
    push Not at ho
    obtain ⟨B,hb,hv⟩ := ho
    have h := hlo B hb v hv 2 (nbr_size deg hb hv)
    norm_num only [Nat.cast_ofNat] at h
    unfold floorRate
    linarith only [h]
  · intro v
    by_cases ho : Outside G v
    · rw [hout v ho]
      exact (rate_interval _).2.trans (by decide +kernel)
    unfold Outside at ho
    push Not at ho
    obtain ⟨B,hb,hv⟩ := ho
    exact ν.hi (fun i => (hp i).upper B hb v hv)
  · intro B hb
    unfold q
    rw [← Law.sum ν B p]
    exact ν.lo (fun i => (hp i).weight B hb)
  · intro v hv
    rw [hout v hv]
    exact (rate_interval _).1
  · intro B hb v hv u hu
    by_cases ho : Outside G u
    · have huv : v ≠ u := by rintro rfl; exact (mem_sdiff.mp hu).2 hv
      have hadj := (G.mem_neighborFinset v u).mp
        ((mem_insert.mp (mem_sdiff.mp hu).1).resolve_left (Ne.symm huv))
      have hD : 0 < blockCount G u :=
        card_pos.mpr ⟨v, mem_filter.mpr ⟨(G.mem_neighborFinset u v).mpr hadj.symm,
          fun h => h B hb hv⟩⟩
      rw [hout u ho, rate, ite_eq_right hD.ne']
    unfold Outside at ho
    push Not at ho
    obtain ⟨C,hc,huc⟩ := ho
    have h := hlo C hc u huc 1 (nbr_size_across sep deg hb hc hv huc hu)
    norm_num only [Nat.cast_one, one_mul] at h
    linarith only [h, show 9*link ≤ 1 by decide +kernel]

end FractionalNine
