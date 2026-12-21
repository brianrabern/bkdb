import Fractional.Certificate
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# A single-round reduction of the fractional bound

Rational colour classes are represented by a finite indexed family of stable sets
with nonnegative rational weights. A vertex may receive more than its demand.
The estimate below uses the weighted Reed theorem as an explicit input.

A simplification of the argument in the notes: thin *all* outside vertices touching
a block to the common rate 2263/22287, rather than the cap 1/9. Then even the
weakest block marginal is only (link − 1/10)/4 below 1/10. At a vertex in an
outside seven-clique there are at most three neighbours outside that clique.
Its own enhanced rate pays for all three shortfalls. This eliminates both
maximal extension and the iterative spending process.
-/

open Finset

namespace FractionalNine

variable {V : Type} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A rational fractional colouring with cost at most c covering demands w. -/
def Covers (c : ℚ) (w : V → ℚ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (S : I → Finset V) (p : I → ℚ),
    (∀ i, G.IsIndepSet ↑(S i)) ∧ (∀ i, 0 ≤ p i) ∧ (∑ i, p i) ≤ c ∧
    ∀ v, w v ≤ ∑ i, if v ∈ S i then p i else 0

def closed (v : V) := insert v (G.neighborFinset v)

def Outside (v : V) : Prop := ∀ B, G.IsNClique 8 B → v ∉ B

/-- The outside-neighbour restriction of Edwards–King Lemma 7. -/
def Separated : Prop :=
  ∀ B, G.IsNClique 8 B → ∀ v ∉ B, ((G.neighborFinset v) ∩ B).card ≤ 1

/-- The rational weighted Reed upper bound (Edwards–King, Theorem 6). -/
def WeightedReed : Prop :=
  ∀ (w : V → ℚ) (c : ℚ), (∀ v, 0 ≤ w v) → 0 ≤ c →
    (∀ v, ∀ C : Finset V, v ∈ C → G.IsClique C →
      (∑ u ∈ closed G v, w u) + (∑ u ∈ C, w u) ≤ 2*c) → Covers G c w

def floorRate : ℚ := (1 - 2*link)/8

/-- The precise sufficient conditions for the first unit of fractional colouring. -/
structure Rates (p : V → ℚ) : Prop where
  cover : Covers G 1 p
  low : ∀ v, floorRate ≤ p v
  high : ∀ v, p v ≤ 1/4
  block : ∀ B, G.IsNClique 8 B → 1 ≤ ∑ u ∈ B, p u
  outer : ∀ v, Outside G v → 1/10 ≤ p v
  across : ∀ B, G.IsNClique 8 B → ∀ v ∈ B, ∀ u ∈ closed G v \ B, link ≤ p u

def remWt (p : V → ℚ) (v : V) : ℚ := 1-y*p v
def remAt (s : ℚ) : ℚ := 1-y*s
def budget : ℚ := 9-y-eps

variable {G}

lemma closed_size (deg : ∀ v, G.degree v ≤ 9) (v : V) :
    (closed G v).card ≤ 10 := by
  rw [closed, card_insert_of_notMem (G.notMem_neighborFinset_self v),
    SimpleGraph.card_neighborFinset_eq_degree]
  exact Nat.succ_le_succ (deg v)

lemma in_closed {C : Finset V} (hc : G.IsClique C) {v} (hv : v ∈ C) :
    C ⊆ closed G v := by
  intro u hu
  by_cases h : v = u
  · exact mem_insert.mpr (.inl h.symm)
  · exact mem_insert.mpr (.inr ((G.mem_neighborFinset v u).mpr (hc hv hu h)))

lemma outside_limit (deg : ∀ v, G.degree v ≤ 9) {B} (hb : G.IsNClique 8 B)
    {v} (hv : v ∈ B) : (closed G v \ B).card ≤ 2 := by
  rw [card_sdiff_of_subset (in_closed hb.isClique hv), hb.card_eq]
  have := closed_size deg v
  omega

/-- A clique of size at least four meeting a block lies within it. -/
lemma large_inside (deg : ∀ v, G.degree v ≤ 9) (sep : Separated G)
    {C B : Finset V} (hc : G.IsClique C) (hsize : 4 ≤ C.card) (hb : G.IsNClique 8 B)
    {v} (hv : v ∈ C) (hvb : v ∈ B) : C ⊆ B := by
  by_contra h
  obtain ⟨u, hu, hu'⟩ := Finset.not_subset.mp h
  have hi : C ∩ B ⊆ G.neighborFinset u ∩ B := by
    intro x hx
    obtain ⟨hx, hxb⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨(G.mem_neighborFinset u x).mpr (hc hu hx (by rintro rfl; contradiction)), hxb⟩
  have h1 := (card_le_card hi).trans (sep B hb u hu')
  have h2 := (card_le_card (sdiff_subset_sdiff (in_closed hc hv) (Subset.refl B))).trans
    (outside_limit deg hb hvb)
  rw [card_sdiff, inter_comm B C] at h2
  omega

omit [Fintype V] [DecidableEq V] in
lemma bound_sum {p : V → ℚ} {S : Finset V} {n : ℕ} {t : ℚ}
    (hs : S.card ≤ n) (ht : 0 ≤ remAt t) (hl : ∀ u ∈ S, t ≤ p u) :
    (∑ u ∈ S, remWt p u) ≤ n * remAt t := by
  calc
    _ ≤ ∑ _u ∈ S, remAt t := by
      refine sum_le_sum fun u hu => ?_
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left (hl u hu) (by decide +kernel : 0 ≤ y)) _
    _ = S.card * remAt t := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hs) ht

lemma nonnegative {p : V → ℚ} (hp : Rates G p) (v : V) : 0 ≤ remWt p v := by
  exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left (hp.high v) (by decide +kernel : 0 ≤ y)).trans
    (by decide +kernel))

private lemma small_case {p : V → ℚ} (hp : Rates G p) (deg : ∀ v, G.degree v ≤ 9)
    (v : V) {C : Finset V} (hc : C.card ≤ 6) :
    (∑ u ∈ closed G v, remWt p u) + (∑ u ∈ C, remWt p u) ≤ 2*budget := by
  have h : 0 ≤ remAt floorRate := by decide +kernel
  apply (add_le_add (bound_sum (closed_size deg v) h (fun u _ => hp.low u))
    (bound_sum hc h (fun u _ => hp.low u))).trans
  decide +kernel

private lemma block_case {p : V → ℚ} (hp : Rates G p) (deg : ∀ v, G.degree v ≤ 9)
    {v : V} {C B : Finset V} (hb : G.IsNClique 8 B) (hv : v ∈ B) (hc : C ⊆ B) :
    (∑ u ∈ closed G v, remWt p u) + (∑ u ∈ C, remWt p u) ≤ 2*budget := by
  have hB : (∑ u ∈ B, remWt p u) ≤ 8-y := by
    unfold remWt
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hb.card_eq, ← mul_sum]
    norm_num
    linarith only [le_mul_of_one_le_right (by decide +kernel : 0 ≤ y) (hp.block B hb)]
  have hC := (sum_le_sum_of_subset_of_nonneg hc (fun i _ _ => nonnegative hp i)).trans hB
  have hd := bound_sum (outside_limit deg hb hv) (by decide +kernel : 0 ≤ remAt link)
    (hp.across B hb v hv)
  rw [← sum_sdiff (in_closed hb.isClique hv)]
  exact (add_le_add (add_le_add hd hB) hC).trans (by decide +kernel)

private lemma outside_case {p : V → ℚ} (hp : Rates G p) (deg : ∀ v, G.degree v ≤ 9)
    {v : V} {C : Finset V} (hc : G.IsClique C) (hv : v ∈ C) (hsize : C.card = 7)
    (ho : ∀ u ∈ C, Outside G u) :
    (∑ u ∈ closed G v, remWt p u) + (∑ u ∈ C, remWt p u) ≤ 2*budget := by
  have h0 : 0 ≤ remAt (1/10) := by decide +kernel
  have hC := bound_sum hsize.le h0 (fun u hu => hp.outer u (ho u hu))
  have hN : (∑ u ∈ closed G v, remWt p u) ≤ 10-y := by
    by_cases hn : ∀ u ∈ closed G v, Outside G u
    · exact (bound_sum (closed_size deg v) h0 (fun u hu => hp.outer u (hn u hu))).trans
        (by decide +kernel)
    unfold Outside at hn
    push Not at hn
    obtain ⟨u,hu,B,hb,hub⟩ := hn
    have hvb := ho v hv B hb
    have hlink : link ≤ p v := by
      refine hp.across B hb u hub v (mem_sdiff.mpr ⟨?_, hvb⟩)
      rcases mem_insert.mp hu with rfl | ha
      · exact mem_insert_self _ _
      · exact mem_insert.mpr (.inr ((G.mem_neighborFinset u v).mpr
          ((G.mem_neighborFinset v u).mp ha).symm))
    have hs : (closed G v \ C).card ≤ 3 := by
      rw [card_sdiff_of_subset (in_closed hc hv), hsize]
      have := closed_size deg v
      omega
    have he : (C.erase v).card ≤ 6 := by rw [card_erase_of_mem hv, hsize]
    have hd := bound_sum hs (by decide +kernel : 0 ≤ remAt floorRate) (fun x _ => hp.low x)
    have hf := bound_sum he h0 (fun x hx => hp.outer x (ho x (mem_of_mem_erase hx)))
    have hg : remWt p v ≤ remAt link :=
      sub_le_sub_left (mul_le_mul_of_nonneg_left hlink (by decide +kernel : 0 ≤ y)) _
    rw [← sum_sdiff (in_closed hc hv), ← add_sum_erase _ _ hv]
    exact (add_le_add hd (add_le_add hg hf)).trans (by decide +kernel)
  exact (add_le_add hN hC).trans (by decide +kernel)

theorem reed_inequality {p : V → ℚ} (hp : Rates G p) (deg : ∀ v, G.degree v ≤ 9)
    (free : G.CliqueFree 9) (sep : Separated G)
    (v : V) (C : Finset V) (hv : v ∈ C) (hc : G.IsClique C) :
    (∑ u ∈ closed G v, remWt p u) + (∑ u ∈ C, remWt p u) ≤ 2*budget := by
  by_cases hs : C.card ≤ 6
  · exact small_case hp deg v hs
  by_cases ho : ∀ u ∈ C, Outside G u
  · have h8 : C.card ≠ 8 := fun h => ho v hv C ⟨hc,h⟩ hv
    have h9 : ¬9 ≤ C.card :=
      fun h => (free.mono h) C ⟨hc,rfl⟩
    exact outside_case hp deg hc hv (by omega) ho
  unfold Outside at ho
  push Not at ho
  obtain ⟨u,hu,B,hb,hub⟩ := ho
  have hs' := large_inside deg sep hc (by omega) hb hu hub
  exact block_case hp deg hb (hs' hv) hs'

omit [Fintype V] [DecidableRel G.Adj] in
/-- Combine the initial fractional colouring and the residual weighted one. -/
theorem assemble {p : V → ℚ} (first : Covers G 1 p) (second : Covers G budget (remWt p)) :
    Covers G (9-eps) (fun _ => 1) := by
  obtain ⟨I, iI, A, a, hA, ha, sa, ca⟩ := first
  obtain ⟨J, iJ, B, b, hB, hb, sb, cb⟩ := second
  have hy : 0 ≤ y := by decide +kernel
  refine ⟨I ⊕ J, inferInstance, Sum.elim A B, Sum.elim (fun i => y * a i) b, ?_, ?_, ?_, ?_⟩
  · rintro (i|j)
    · exact hA i
    · exact hB j
  · rintro (i|j)
    · exact mul_nonneg hy (ha i)
    · exact hb j
  · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← mul_sum]
    exact (add_le_add (mul_le_mul_of_nonneg_left sa hy) sb).trans (by decide +kernel)
  · intro v
    have eq : (∑ i, if v ∈ A i then y * a i else 0) =
        y * ∑ i, if v ∈ A i then a i else 0 := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by split <;> simp
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    erw [eq]
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (ca v) hy) (cb v))
    unfold remWt
    exact le_of_eq (by ring)

theorem fractional_of_rates (reed : WeightedReed G) (deg : ∀ v, G.degree v ≤ 9)
    (free : G.CliqueFree 9) (sep : Separated G) {p : V → ℚ} (hp : Rates G p) :
    Covers G (9-eps) (fun _ => 1) :=
  assemble hp.cover (reed _ _ (nonnegative hp) (by decide +kernel : 0 ≤ budget)
    (reed_inequality hp deg free sep))

end FractionalNine
