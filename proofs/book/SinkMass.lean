import SinkSlices

/-! # The number of deficient fixed vertices is conserved -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition Relation
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t u : Sides V} {b : Bool}
    {K : Holds V} {D C A B : Finset V} {p : V → V} {z : V}

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) s)
    (path : ReflTransGen (P.Move G r K b) s t)
include m sel sink path

omit sel sink path in
private theorem release_sum (cur : (P.chosen G r).current K s) (b : Bool) :
    crossing G (s b) (releaseSetAt G s b) = (releaseSetAt G s b).card * 5 := by
  classical
  unfold crossing
  rw [← smul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro v hv
  obtain ⟨vs,no⟩ := mem_sdiff.mp hv
  have rel : Release G (s b) v := by_contra fun bad => no (mem_filter.mpr ⟨vs,bad⟩)
  exact ((cur.1.1.1 b).1.opposite (m.degree_le _) vs rel.2).1

omit m sel sink path [Fintype V] in
private theorem total_split (G : SimpleGraph V) [DecidableRel G.Adj] (s : Sides V)
    (b : Bool) (A : Finset V) :
    crossing G (s b) A = crossing G (fixed G s b) A + crossing G (releaseSetAt G s b) A := by
  classical
  unfold crossing
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  rw [releaseSetAt,← degIn_union disjoint_sdiff,
    union_sdiff_of_subset (show fixed G s b ⊆ s b from filter_subset ..)]

omit m sel sink path in
private theorem total_holes (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : Sides V) (K : Holds V) (s : Sides V) (b : Bool) :
    ∑ i ∈ fixed G s b, (degIn G (s b) i + if i ∈ P.holes G r K s b then 1 else 0) =
      crossing G (s b) (fixed G s b) + (P.holes G r K s b).card := by
  classical
  have sub : P.holes G r K s b ⊆ fixed G s b := filter_subset ..
  rw [sum_add_distrib,sum_boole,filter_mem_eq_inter,inter_eq_right.mpr sub]
  rfl

/-- Every release has side degree five. As the release graph is
unchanged, the total degree of the fixed vertices stays constant. -/
theorem holes_card (cur : (P.chosen G r).current K s) :
    (P.holes G r K s b).card = (P.holes G r K t b).card := by
  have now : (P.chosen G r).current K t := by
    cases path with
    | refl => exact cur
    | tail _ e =>
      obtain ⟨_,_,_,_,_,_,rfl,h⟩ := e
      exact h
  have eq := fixed_eq m sel sink path
  have h := sum_congr (f := fun i => degIn G (s b) i + if i ∈ P.holes G r K s b then 1 else 0)
    (g := fun i => degIn G (t b) i + if i ∈ P.holes G r K t b then 1 else 0)
    eq.symm (fun _ k => degree_plus_hole m sel sink path (eq.le k))
  rw [total_holes,total_holes,total_split,total_split G t,eq] at h
  have x := release_sum m cur b
  have y := release_sum m now b
  obtain ⟨cards,num⟩ := release_totals m sel sink path
  rw [total_split,crossing_comm G (fixed G s b)] at x
  rw [total_split,eq,crossing_comm G (fixed G s b),cards,num] at y
  omega

#print axioms holes_card
end ThreeEdges.Support.Policy
