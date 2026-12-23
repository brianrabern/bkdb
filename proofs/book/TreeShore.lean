import TreeDensity

/-! # The only possible separated shore in a tree is a detachable four -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {x y w z : V} {R Q D E : Finset V}
open BK9.V3
variable {J : SimpleGraph V} [DecidableRel J.Adj] {W X Y C T : Finset V}
    {K : Holds V} {u v : V}


def Detachable (J : SimpleGraph V) (W : Finset V) (x : V) :=
  ∃ v L R, OrderedShores J W L R x v ∧ R.card = 4

omit [Fintype V] in
theorem boundary_count (h : CriticalOn J W) (p : OrderedShores J W R T x v)
    (dx : degIn J W x ≤ 5) (dv : degIn J W v ≤ 5) :
    degIn J R x = 3 ∧ degIn J R v = 3 ∧ degIn J T x = 2 ∧ degIn J T v = 2 ∧
    degIn J W x = 5 ∧ degIn J W v = 5 := by
  classical
  have j := p.ore_join h
  have a := (p.edge_critical h).min_degree j.hx
  have b := (p.edge_critical h).min_degree j.hy
  have c := (p.split_critical h).min_degree (mem_insert_self x T)
  rw [j.deg_split] at c
  have d := j.deg_x
  have e := j.deg_y
  have lx : degIn J W x = degIn J R x + degIn J T x := by
    rw [p.support,add_degree (by simp [p.ne,p.xout]),add_degree p.yout,degIn_union p.dis]
    simp [p.missing h]
  have lv : degIn J W v = degIn J R v + degIn J T v := by
    rw [p.support,add_degree (by simp [p.ne,p.xout]),add_degree p.yout,degIn_union p.dis]
    simp [show ¬ J.Adj v x from fun a => p.missing h a.symm]
  omega

omit [Fintype V] in
private theorem incidences_le (j : Witness G X J W) (S : Finset V) :
    incidences J S ≤ incidences G S := sum_le_sum fun v _ => inside_degree j S v

/-- On the edge side each deleted vertex needs three contacts.
With at most one common contact that side has at least five vertices.
Restoring the edge would produce a critical graph below the density bound. -/
private theorem not_edge (j : Witness G X J W) (p : OrderedShores J W T R x v)
    (dx : degIn J W x ≤ 5) (dv : degIn J W v ≤ 5)
    (tree : Partition.Tree G C) (inc : T ⊆ C)
    (one : (anchors J T x ∩ anchors J T v).card ≤ 1) : False := by
  classical
  obtain ⟨a,d,_⟩ := boundary_count j.critical p dx dv
  have num := card_union_add_card_inter (anchors J T x) (anchors J T v)
  have bound : (anchors J T x ∪ anchors J T v).card ≤ T.card :=
    card_le_card (union_subset (filter_subset ..) (filter_subset ..))
  have sz : 5 ≤ T.card := by unfold degIn at a d; omega
  have sparse := (tree.sparse inc p.left).2 sz
  let F := J ⊔ edge x v
  have eq (u : V) : degIn F T u = degIn J T u := by
    unfold degIn
    congr 1
    ext z
    rw [mem_anchors,mem_anchors]
    refine and_congr_right fun hz => ?_
    unfold F; rw [p.restored_adj]
    have zx : z ≠ x := fun e => p.swap.x_not (e ▸ hz)
    have zv : z ≠ v := fun e => p.swap.y_not (e ▸ hz)
    simp [zx,zv]
  have le : incidences F T ≤ incidences G T := by
    unfold incidences
    simp_rw [eq]
    exact incidences_le j _
  have ox : x ∉ insert v T := by simp [p.ne,p.swap.x_not]
  have den := (p.edge_critical j.critical).potential_le_five
  rw [potential_degreeSum,card_insert_of_notMem ox,card_insert_of_notMem p.swap.y_not] at den
  change 9 * _ - 2 * (incidences F (insert x (insert v T)) : ℤ) ≤ 5 at den
  have xv : F.Adj x v := (p.restored_adj ..).mpr (.inr (.inl ⟨rfl,rfl⟩))
  rw [incidence_insert ox,incidence_insert p.swap.y_not,add_degree p.swap.y_not,
    ite_eq_left xv,eq,eq,a,d] at den
  omega

theorem tree_shore (j : Witness G X J W) (p : PairShores J W R T x v)
    (dx : degIn J W x ≤ 5) (dv : degIn J W v ≤ 5)
    (tree : Partition.Tree G C) (inc : T ⊆ C)
    (one : (anchors J T x ∩ anchors J T v).card ≤ 1) :
    OrderedShores J W R T x v ∧ T.card = 4 ∧ degIn J W v = 5 := by
  classical
  have o := (p.order j.critical).resolve_right fun e => not_edge j e dx dv tree inc one
  obtain ⟨_,_,a,d,_,five⟩ := boundary_count j.critical o dx dv
  have lo := (o.split_critical j.critical).order_ge
  rw [card_insert_of_notMem p.x_not] at lo
  refine ⟨o,?_,five⟩
  by_contra ne
  have sparse := (tree.sparse inc p.right).2 (by omega)
  have eq (u) (hu : u ∈ T) :
      degIn J W u = degIn J T u + degIn J ({x,v} : Finset V) u := by
    rw [← degIn_union (show Disjoint T ({x,v} : Finset V) by
      exact Finset.disjoint_left.mpr fun z h k => (mem_insert.mp k).elim (fun e => p.x_not (e ▸ h)) (fun e => p.y_not ((mem_singleton.mp e) ▸ h)))]
    unfold degIn
    congr 1
    ext z
    simp only [mem_anchors,mem_union,mem_insert,mem_singleton,p.support]
    have := p.apart
    grind [SimpleGraph.Adj.symm]
  have min := sum_le_sum (s := T) (fun u hu => (j.critical.min_degree (p.rsub hu)).trans (eq u hu).le)
  rw [sum_add_distrib,sum_const,smul_eq_mul] at min
  have cross := crossing_comm J T {x,v}
  unfold crossing at cross
  rw [sum_insert (by simpa using p.ne),sum_singleton,a,d] at cross
  rw [← cross] at min
  have := incidences_le j T
  unfold incidences at *
  omega

#print axioms tree_shore
end ThreeEdges.Support.Policy
