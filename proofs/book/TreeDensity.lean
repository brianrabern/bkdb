import TreeContacts

/-! # A witness cannot fit behind two adjacent releases -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {x y w z : V} {R Q D E : Finset V}
open BK9.V3
variable {J : SimpleGraph V} [DecidableRel J.Adj] {W X Y C T : Finset V}
    {K : Holds V} {u v : V}

omit [Fintype V] in
theorem add_degree (out : v ∉ T) :
    degIn J (insert v T) x = degIn J T x + if J.Adj x v then 1 else 0 := by
  by_cases e : J.Adj x v <;> simp [degIn,anchors,filter_insert,e,out]

omit [Fintype V] in
theorem inside_degree (j : Witness G X J W) (T : Finset V) (z : V) : degIn J T z ≤ degIn G T z := by
  exact card_le_card (fun _ h => mem_anchors.mpr ⟨(mem_anchors.mp h).1,j.edges (mem_anchors.mp h).2⟩)

/-- If the two deleted vertices have disjoint contacts in the tree,
density forces an interior high, whose five contacts need a third block. -/
theorem no_cover (j : Witness G X J W) (tree : Partition.Tree G C) (inc : T ⊆ C)
    (cov : W = insert x (insert v T)) (xo : x ∉ T) (vo : v ∉ T) (e : J.Adj x v)
    (dx : degIn J W x ≤ 5) (dv : degIn J W v ≤ 5)
    (apart : Disjoint (anchors J T x) (anchors J T v))
    (away : ∀ u ∈ T, 5 ≤ degIn J W u → ¬ J.Adj u x ∧ ¬ J.Adj u v) : False := by
  have ox : x ∉ insert v T := by simp [e.ne,xo]
  have size : W.card = T.card + 1 + 1 := by rw [cov,card_insert_of_notMem ox,card_insert_of_notMem vo]
  have sum : degIn J T x + degIn J T v ≤ T.card := by
    unfold degIn
    rw [← card_union_of_disjoint apart]
    exact card_le_card (union_subset (filter_subset ..) (filter_subset ..))
  have xeq : degIn J W x = degIn J T x + 1 := by
    rw [cov,add_degree ox,add_degree vo]; simp [e]
  have veq : degIn J W v = degIn J T v + 1 := by
    rw [cov,add_degree ox,add_degree vo]; simp [e.symm]
  have den := j.critical.potential_le_five
  rw [potential_degreeSum] at den
  change 9 * (W.card : ℤ) - 2 * (incidences J W : ℤ) ≤ 5 at den
  by_cases high : ∃ u ∈ T, 5 ≤ degIn J W u
  · obtain ⟨u,ut,hu⟩ := high
    obtain ⟨a,b⟩ := away u ut hu
    rw [cov,add_degree ox,add_degree vo,ite_eq_right a,ite_eq_right b] at hu
    have bound := sparse_eight tree inc ut (.inr (hu.trans (inside_degree j T u)))
    have le : incidences J T ≤ incidences G T := sum_le_sum (fun v _ => inside_degree j T v)
    have total : incidences J W = incidences J T + 2 * degIn J T v + 2 * (degIn J T x + 1) := by
      rw [cov,incidence_insert ox,incidence_insert vo,add_degree vo,ite_eq_left e]
    omega
  push Not at high
  have lo : (∑ u ∈ T, degIn J W u) ≤ T.card * 4 :=
    (sum_le_card_nsmul T _ 4 (fun u h => Nat.le_of_lt_succ (high u h))).trans (by simp)
  have eq : incidences J W = degIn J W x + (degIn J W v + ∑ u ∈ T, degIn J W u) := by
    unfold incidences
    rw [cov,sum_insert ox,sum_insert vo]
  omega

#print axioms no_cover
end ThreeEdges.Support.Policy
