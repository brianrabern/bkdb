import ActiveRow

/-! # A surviving high keeps its entire neighbourhood -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {x y w z : V} {R Q D E : Finset V}
open BK9.V3
variable {J : SimpleGraph V} [DecidableRel J.Adj] {W X Y C T : Finset V}
    {K : Holds V} {u v : V}


def Interior (J : SimpleGraph V) (W : Finset V) (u : V) :=
  ∃ x y L T, OrderedShores J W L T x y ∧ T.card = 4 ∧ u ∈ T

omit [Fintype V] [DecidableRel J.Adj] in
theorem flip_shores (p : OrderedShores J W R T x y) :
    OrderedShores J W R T y x := by
  refine ⟨⟨by rw [insert_comm]; exact p.support,p.yout,p.xout,p.ne.symm,p.dis,
    p.left,p.right,p.apart⟩,?_,?_⟩
  · intro c h
    rw [insert_comm] at h
    exact (p.equal c h).symm
  intro c h
  rw [insert_comm] at h
  exact (p.different c h).symm

omit [Fintype V] in
/-- Four vertices need sixteen incidences. At most twelve are internal
and the ordered cut contributes exactly four more. -/
theorem interior_low (h : CriticalOn J W) (cap : ∀ u ∈ W, degIn J W u ≤ 5)
    (u : V) (inside : Interior J W u) : degIn J W u = 4 := by
  obtain ⟨x,y,L,T,p,four,ut⟩ := inside
  obtain ⟨_,_,a,b,_⟩ := boundary_count h p (cap x p.hx) (cap y p.hy)
  have le (z) (hz : z ∈ T) : degIn J W z ≤ 3 + degIn J ({x,y} : Finset V) z := by
    have small : degIn J T z ≤ 3 := by
      have e := card_le_card (anchors_subset_erase J T z)
      rw [card_erase_of_mem hz,four] at e
      exact e
    refine le_trans ?_ (Nat.add_le_add_right small _)
    rw [← degIn_union (show Disjoint T ({x,y} : Finset V) by
      exact Finset.disjoint_left.mpr fun v k l => (mem_insert.mp l).elim (fun e => p.x_not (e ▸ k))
        (fun e => p.y_not ((mem_singleton.mp e) ▸ k)))]
    apply card_le_card
    intro v hv
    obtain ⟨vw,e⟩ := mem_anchors.mp hv
    rw [p.support] at vw
    refine mem_anchors.mpr ⟨?_,e⟩
    rcases mem_insert.mp vw with rfl | k
    · simp
    rcases mem_insert.mp k with rfl | k
    · simp
    exact mem_union_left _ ((mem_union.mp k).resolve_left (fun l => p.apart v l z hz e.symm))
  have total := sum_le_sum le
  rw [sum_add_distrib,sum_const,smul_eq_mul,four] at total
  have cross := crossing_comm J T {x,y}
  unfold crossing at cross
  rw [sum_insert (by simpa using p.ne),sum_singleton,a,b] at cross
  rw [← cross] at total
  have lo (z) (hz : z ∈ T) := h.min_degree (p.rsub hz)
  have eq : ∑ _z ∈ T, 4 = ∑ z ∈ T, degIn J W z := by
    apply le_antisymm (sum_le_sum lo)
    rw [sum_const,smul_eq_mul,four]
    exact total
  exact ((sum_eq_sum_iff_of_le lo).mp eq u ut).symm

omit [Fintype V] in
theorem survives (h : CriticalOn J W) (cap : ∀ u ∈ W, degIn J W u ≤ 5)
    (xw : x ∈ W) (hi : 5 ≤ degIn J W x) (safe : ¬ Detachable J W x) :
    ¬ Interior J W x ∧ ∀ v, J.Adj x v → ¬ Interior J W v := by
  have no : ¬ Interior J W x := fun i => by have := interior_low h cap x i; omega
  refine ⟨no,?_⟩
  rintro v e ⟨a,b,L,T,p,four,vt⟩
  rw [p.support] at xw
  rcases mem_insert.mp xw with rfl | k
  · exact safe ⟨_,_,_,p,four⟩
  rcases mem_insert.mp k with rfl | k
  · exact safe ⟨_,_,_,flip_shores p,four⟩
  exact (mem_union.mp k).elim (fun l => p.apart x l v vt e) (fun t => no ⟨_,_,_,_,p,four,t⟩)

#print axioms survives
end ThreeEdges.Support.Policy
