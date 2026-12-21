import SixBranch.BranchPaint

/-! # Degree-six branching via the sparse critical graph density bound

The new graph-theoretic assertion is proved relative to one explicitly named
literature input, `DensitySix`. No proof of that input is assumed by the kernel.
`branchingOfDensity` is the unconditional version with a degree-sum premise.
-/

open Finset BK9

namespace BranchSix

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {C H D : Finset V}

/-- The high vertices of the restriction to C. -/
def highs (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) :=
  C.filter (fun v => degIn G C v = 6)

/-- A degree-six vertex of the restriction has three or more degree-six neighbours. -/
def Branches (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) : Prop :=
  ∃ v ∈ highs G C, 3 ≤ degIn G (highs G C) v

/-- The two degree sums imply at most five low edges, and at most four when
there are six or more high vertices. -/
theorem budgets (hd : Disjoint H D)
    (high : ∀ v ∈ H, degIn G (H ∪ D) v = 6)
    (low : ∀ v ∈ D, degIn G (H ∪ D) v = 5)
    (two : ∀ v ∈ H, degIn G H v ≤ 2)
    (size : 7 ≤ (H ∪ D).card)
    (density : 28 * (H ∪ D).card ≤ 5 * vol G (H ∪ D) + 8) :
    vol G D ≤ 10 ∧ (6 ≤ H.card → vol G D ≤ 8) := by
  have full : vol G (H ∪ D) = H.card * 6 + D.card * 5 := by
    unfold vol
    rw [sum_union hd, sum_const_nat high, sum_const_nat low]
  have cross : H.card * 4 ≤ ∑ v ∈ H, degIn G D v := by
    have h : ∀ v ∈ H, 4 ≤ degIn G D v := by
      intro v hv
      have h1 := high v hv
      rw [degIn_union hd] at h1
      have := two v hv
      omega
    simpa using sum_le_sum (s := H) (f := fun _ => 4) (g := degIn G D) h
  have count : vol G D + (∑ v ∈ H, degIn G D v) = D.card * 5 := by
    rw [CutIdentity.sum_comm H D]
    unfold vol
    rw [← sum_add_distrib]
    exact sum_const_nat (fun v hv => by rw [add_comm, ← degIn_union hd, low v hv])
  rw [full, card_union_of_disjoint hd] at density
  rw [card_union_of_disjoint hd] at size
  obtain ⟨j,hj⟩ : Even (vol G D) := CutIdentity.even_sum D
  omega

/-- A five-colour-critical vertex set branches if it meets the degree-sum
threshold of the six-critical non-Ore bound. No edge minimality is needed here. -/
theorem branchingOfDensity (crit : Crit G 5 C) (max : ∀ v ∈ C, degIn G C v ≤ 6)
    (free : G.CliqueFree 6) (density : 28 * C.card ≤ 5 * vol G C + 8) :
    Branches G C := by
  let H := highs G C
  let D := C \ H
  have hs : H ⊆ C := filter_subset _ _
  have part : H ∪ D = C := union_sdiff_of_subset hs
  have hd : Disjoint H D := disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx
  have high : ∀ v ∈ H, degIn G (H ∪ D) v = 6 := by
    rw [part]
    exact fun v hv => (mem_filter.mp hv).2
  have low : ∀ v ∈ D, degIn G (H ∪ D) v = 5 := by
    rw [part]
    intro v hv
    obtain ⟨hv', hn⟩ := mem_sdiff.mp hv
    have h1 := max v hv'
    have h2 := crit.le_degIn hv'
    have h3 : degIn G C v ≠ 6 := fun h => hn (mem_filter.mpr ⟨hv', h⟩)
    omega
  by_contra hn
  have two : ∀ v ∈ H, degIn G H v ≤ 2 :=
    fun v hv => Nat.le_of_not_gt fun h => hn ⟨v, hv, h⟩
  have size : 7 ≤ C.card := by
    obtain ⟨v, hv, hv6⟩ := crit.exists_high (by decide) (fun K _ => free K)
    have := CutIdentity.degIn_lt (G := G) hv
    omega
  have hb := budgets hd high low two (by rwa [part]) (by rwa [part])
  have s : Split G H D := ⟨hd, by rw [part]; exact crit.1, high, low, two, hb.1⟩
  obtain ⟨Z, hz, hc⟩ := s.core
  exact s.recolour hz hc free hb.2

/-- The required specialization of Kostochka–Yancey, *A Brooks-type result
for sparse critical graphs*, Theorem 6, arXiv:1408.0846. A six-critical graph
with maximum degree six and no K₆ is non-Ore. At the last Ore composition
the identified vertices have degree sum at least 4 + 4 + 5 > 12.

The carrier may include isolated vertices outside C. Requiring colourability
on C after every proper spanning edge deletion ensures edge criticality.
The degree sum `vol G C` is twice the number of edges inside C. -/
def DensitySix (V : Type*) [Fintype V] [DecidableEq V] : Prop :=
  ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V),
    Crit G 5 C → (∀ J : SimpleGraph V, J < G → ColOn J C 5) →
    (∀ v, G.degree v ≤ 6) → G.CliqueFree 6 → 28 * C.card ≤ 5 * vol G C + 8

variable [Fintype V]

omit [DecidableEq V] in
/-- Lift a branch in a subgraph to its ambient graph. -/
theorem liftBranch {J : SimpleGraph V} [DecidableRel J.Adj] (hle : G ≤ J)
    (max : ∀ v, J.degree v ≤ 6) (h : Branches G C) :
    ∃ v, J.degree v = 6 ∧ 3 ≤ degIn J (univ.filter fun y => J.degree y = 6) v := by
  have sat : ∀ x ∈ highs G C, J.degree x = 6 := by
    intro x hx
    have h1 : degIn G C x = 6 := (mem_filter.mp hx).2
    have h2 : G.degree x ≤ J.degree x := SimpleGraph.degree_le_of_le hle
    have h3 := degIn_le_degree (G := G) C x
    have h4 := max x
    omega
  obtain ⟨x, hx, hb⟩ := h
  refine ⟨x, sat x hx, hb.trans (card_le_card ?_)⟩
  intro y hy
  obtain ⟨hy', hadj⟩ := mem_anchors.mp hy
  exact mem_anchors.mpr ⟨mem_filter.mpr ⟨mem_univ _, sat y hy'⟩, hle hadj⟩

/-- Degree-six branching. The sole external input is `DensitySix V`. -/
theorem degreeSixBranching (density : DensitySix V) (max : ∀ v, G.degree v ≤ 6)
    (free : G.CliqueFree 6) (bad : ¬ G.Colorable 5) :
    ∃ v, G.degree v = 6 ∧ 3 ≤ degIn G (univ.filter fun y => G.degree y = 6) v := by
  classical
  let S := {J : SimpleGraph V | J ≤ G ∧ ¬ J.Colorable 5}
  obtain ⟨J, hj⟩ := S.toFinite.exists_minimal (show S.Nonempty from ⟨G, le_rfl, bad⟩)
  have hle : J ≤ G := hj.1.1
  have hbad : ¬ J.Colorable 5 := hj.1.2
  obtain ⟨C, _, hc⟩ := exists_crit univ (mt (colOn_univ_iff J 5).mp hbad)
  have edge : ∀ K : SimpleGraph V, K < J → ColOn K C 5 := by
    intro K hk
    have hcol : K.Colorable 5 := by
      by_contra h
      exact hj.not_lt ⟨hk.le.trans hle, h⟩ hk
    exact ((colOn_univ_iff K 5).mpr hcol).mono (subset_univ C)
  have maxJ : ∀ v, J.degree v ≤ 6 :=
    fun v => (SimpleGraph.degree_le_of_le hle).trans (max v)
  have freeJ := SimpleGraph.CliqueFree.anti hle free
  exact liftBranch hle max (branchingOfDensity hc
    (fun v _ => (degIn_le_degree C v).trans (maxJ v)) freeJ (density J C hc edge maxJ freeJ))


end BranchSix
