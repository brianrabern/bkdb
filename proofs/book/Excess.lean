import LowFours

/-! # Bounding the excess by the edges among the lows

Select the isolated highs and one end of each isolated high edge.
Each selected high has room for at most one neighbour among the
other highs. The strict kernel inequality pays for the selected
vertices and their neighbours together.
-/
namespace ThreeEdges.Fours
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition ThreeEdges.Cut
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V}
local notation "L" => lo G S
local notation "H" => hi G S

/-- In a union of high cliques, count the vertices of the singletons and fours. -/
def extreme (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :=
  (hi G S).filter fun v => degIn G (hi G S) v = 0 ∨ 3 ≤ degIn G (hi G S) v

private theorem select :
    ∃ I ⊆ H, (∀ i ∈ I, ∀ j ∈ I, ¬ G.Adj i j) ∧ (∀ i ∈ I, degIn G H i ≤ 1) ∧
      ∀ i ∈ (H) \ I, degIn G H i ≤ 1 → 0 < degIn G I i := by
  classical
  let C := (hi G S).powerset.filter fun I =>
    (∀ i ∈ I, ∀ j ∈ I, ¬ G.Adj i j) ∧ (∀ i ∈ I, degIn G H i ≤ 1)
  obtain ⟨I,h,best⟩ := exists_max_image C card ⟨∅,by simp [C]⟩
  obtain ⟨s,ind,small⟩ := mem_filter.mp h
  refine ⟨I,mem_powerset.mp s,ind,small,?_⟩
  intro v hv d
  obtain ⟨vh,out⟩ := mem_sdiff.mp hv
  by_contra no
  have miss (i) (a : i ∈ I) (e : G.Adj v i) : False :=
    no (degIn_pos_iff.mpr ⟨i,a,e⟩)
  have ok : insert v I ∈ C := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset vh (mem_powerset.mp s)),?_,?_⟩
    · intro i hi j hj e
      rcases mem_insert.mp hi with rfl|a <;> rcases mem_insert.mp hj with rfl|b
      · exact e.ne rfl
      · exact miss _ b e
      · exact miss _ a e.symm
      exact ind _ a _ b e
    intro i hi
    rcases mem_insert.mp hi with rfl|a
    · exact d
    exact small _ a
  have := best _ ok
  rw [card_insert_of_notMem out] at this
  omega

private theorem potential_eq_diff (m : Core G S) :
    potential G S = ((lo G S).card : ℤ) - (hi G S).card := by
  rw [m.crit.potential_low_high m.degree]
  have eq : (H) = S.filter fun v => degIn G S v = 5 := by
    ext v
    refine ⟨fun a => mem_filter.mpr (high m a),fun a => ?_⟩
    obtain ⟨s,d⟩ := mem_filter.mp a
    exact mem_sdiff.mpr ⟨s,fun b => by have := (mem_filter.mp b).2; omega⟩
  rw [eq]

/-- Strict as soon as a low is present. No separation assumption is used. -/
theorem excess (m : Core G S) (pos : (lo G S).Nonempty) :
    3 * potential G S + (extreme G S).card < (incidences G (lo G S) : ℤ) := by
  classical
  obtain ⟨I,sub,ind,small,hit⟩ := select (G := G) (S := S)
  let R := hi G S \ I
  let p := fun v => if degIn G H v = 0 ∨ 3 ≤ degIn G H v then 1 else 0
  have cost (v) (a : v ∈ I) : degIn G R v + p v ≤ 1 := by
    have := degIn_mono (G := G) (show R ⊆ H from sdiff_subset) v
    have := small v a
    unfold p
    split_ifs <;> omega
  have cover (v) (a : v ∈ R) : degIn G L v + p v ≤ 3 + degIn G I v := by
    have d := part (G := G) (S := S) v
    rw [(high m (mem_sdiff.mp a).1).2] at d
    have := degIn_mono (G := G) sub v
    unfold p
    by_cases b : degIn G H v ≤ 1
    · have := hit v a b
      split_ifs <;> omega
    split_ifs <;> omega
  have k := m.crit.crossing_strict low_sub (sub.trans sdiff_subset)
    (fun _ a => (mem_filter.mp a).2) (fun _ a => (high m (sub a)).2)
    (.inr ind) (by have := card_pos.mpr pos; omega)
  have c := sum_le_sum cost
  have t := sum_le_sum cover
  rw [sum_add_distrib,sum_const,smul_eq_mul,← crossing,crossing_comm] at c
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,← crossing,← crossing] at t
  have total := sum_congr (s₁ := lo G S) rfl (fun v a =>
    (part (G := G) (S := S) v).trans (show degIn G S v = 4 from (mem_filter.mp a).2))
  rw [sum_add_distrib,sum_const,smul_eq_mul,← incidences,← crossing,crossing_comm,
    crossing,← sum_sdiff sub] at total
  have pen : (extreme G S).card = (∑ v ∈ R, p v) + ∑ v ∈ I, p v := by
    rw [show (∑ v ∈ R, p v) + ∑ v ∈ I, p v = ∑ v ∈ hi G S, p v from sum_sdiff sub]
    exact card_filter ..
  have size : R.card + I.card = (hi G S).card := card_sdiff_add_card_eq_card sub
  change incidences G (lo G S) + (crossing G (lo G S) R + crossing G (lo G S) I) = _ at total
  rw [potential_eq_diff m]
  omega

/-- A second estimate, effective when a few vertices cover many low edges.
For each high we charge at least two, even when it sees fewer members of I. -/
def slack (G : SimpleGraph V) [DecidableRel G.Adj] (S I : Finset V) :=
  ∑ v ∈ hi G S, (2 - degIn G I v)

theorem cover_excess (m : Core G S) {I : Finset V} (sub : I ⊆ lo G S) (pos : I.Nonempty)
    (ind : ∀ i ∈ I, ∀ j ∈ I, ¬ G.Adj i j) :
    2 * potential G S + (lo G S).card + slack G S I <
      3 * (((lo G S) \ I).card : ℤ) + crossing G ((lo G S) \ I) I := by
  classical
  let B := (hi G S).filter fun v => 2 < degIn G I v
  have bh : B ⊆ hi G S := filter_subset ..
  have k := m.crit.crossing_strict (sub.trans low_sub) (bh.trans sdiff_subset)
    (fun _ a => (mem_filter.mp (sub a)).2) (fun _ a => (high m (bh a)).2)
    (.inl ind) (by have := card_pos.mpr pos; omega)
  have split (v) (_ : v ∈ hi G S) :
      degIn G I v + (2 - degIn G I v) + (if 2 < degIn G I v then 2 else 0) =
      2 + (if 2 < degIn G I v then degIn G I v else 0) := by split_ifs <;> omega
  have cap := sum_congr (s₁ := hi G S) rfl split
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,
    sum_const,sum_const,smul_eq_mul,smul_eq_mul] at cap
  change crossing G I (hi G S) + slack G S I + B.card * 2 =
    (hi G S).card * 2 + crossing G I B at cap
  have count (v) (a : v ∈ I) : degIn G ((lo G S) \ I) v + degIn G H v = 4 := by
    have z : degIn G I v = 0 := by
      apply card_eq_zero.mpr
      exact eq_empty_iff_forall_notMem.mpr fun i t =>
        ind v a i (mem_anchors.mp t).1 (mem_anchors.mp t).2
    have h := degIn_union (G := G) (disjoint_sdiff (s := I) (t := lo G S)) v
    rw [union_sdiff_of_subset sub,z,zero_add] at h
    rw [← h,part]
    exact (mem_filter.mp (sub a)).2
  have c := sum_congr (s₁ := I) rfl count
  rw [sum_add_distrib,sum_const,smul_eq_mul,← crossing,← crossing,
    crossing_comm G (hi G S)] at c
  have := card_sdiff_add_card_eq_card sub
  rw [potential_eq_diff m]
  omega

open ThreeEdges.TwoExits
/-- The two bounds only need checking beyond both estimates, and at a
high vertex with at least four neighbours outside the packed fours. -/
def Remainder : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V), Core G S → 5 < S.card → FiveAcross G S →
    ∀ r : ℤ, (r = 5 ∨ (r = 2 ∧ SparseFours G S)) →
    (∃ v ∈ hi G S, degIn G (packed G S) v ≤ 1) →
    3 * (r+1) + (extreme G S).card < (incidences G (lo G S) : ℤ) →
    (∀ I ⊆ lo G S, I.Nonempty → (∀ i ∈ I, ∀ j ∈ I, ¬ G.Adj i j) →
      2 * (r+1) + (lo G S).card + slack G S I <
        3 * (((lo G S) \ I).card : ℤ) + crossing G ((lo G S) \ I) I) →
    potential G S ≤ r

theorem reduce_excess (h : Remainder) : ReducedBalance := by
  intro V ft eq G adj S m big five
  have bound (r : ℤ) (ok : r = 5 ∨ (r = 2 ∧ SparseFours G S)) : potential G S ≤ r := by
    by_contra! large
    have pos : (lo G S).Nonempty := by
      rw [potential_eq_diff m] at large
      apply card_pos.mp
      rcases ok with a|⟨a,_⟩ <;> omega
    apply large.not_ge
    apply h V G S m big five r ok (sparse_at_high m big five)
    · have := excess m pos
      omega
    intro I sub ne ind
    have := cover_excess m sub ne ind
    omega
  exact ⟨bound 5 (.inl rfl),fun sp => bound 2 (.inr ⟨rfl,sp⟩)⟩

theorem book_of_remainder (h : Remainder) (k : ℕ) (hk : 9 ≤ k) : Bridge.BKat k :=
  book_of_reduced (reduce_excess h) k hk

end ThreeEdges.Fours
