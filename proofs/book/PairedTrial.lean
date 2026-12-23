import TrialLaw

/-! # Opposing records give a permanent exchange rule -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {x y w z : V} {R Q D E : Finset V}
open BK9.V3
variable {J : SimpleGraph V} [DecidableRel J.Adj] {W X Y C T : Finset V}
    {K : Holds V} {u v : V}


theorem two_records (br : P.Best G r) (e : P.has G r b E) (d : P.has G r (!b) D)
    (xe : x ∈ E) (xd : x ∈ D) : ¬ P.Player G r x := by
  intro p
  have n := p.only br ⟨br.1,rfl⟩ e xe
  have t := p.only br ⟨br.1,rfl⟩ d xd
  have := (Prod.mk.inj (Option.some.inj (n.symm.trans t))).1
  cases b <;> contradiction

/-- The two records are read at the reference state. Neither the four
occupants nor the releasing side of an individual vertex is permanent. -/
theorem paired_swap (m : Reverse.Minimum G) (br : P.Best G r)
    (cs : P.optimal G r (P.splitSix G r) s)
    (e : P.has G r b E) (d : P.has G r (!b) D)
    (rx : Release G (s b) x) (big : Large G x) (xe : x ∈ E) (xd : x ∈ D)
    (we : w ∈ E) (wd : w ∈ D) (ws : w ∈ s (!b)) :
    w ∈ anchors G (s (!b)) x ∧ P.tag G r w = P.tag G r x ∧
    P.optimal G r (P.splitSix G r) (exchange s b x w) := by
  have c := cs.1.1
  obtain ⟨a,eq⟩ := (With.transfer ⟨br.1,rfl⟩ cs.1 e).occupants (c b).1.left
  have xr := mem_inter.mpr ⟨xe,rx.1⟩
  have wr : Completes G (E ∩ s b) w :=
    (mem_carrier.mp (eq.ge we)).resolve_left
      (fun h => Finset.disjoint_right.mp (c b).1.disj ws (mem_inter.mp h).2)
  have q := rx.face m c
  have wq := opposite_mem c a xr wr
  have inside := (large_pair m big a.four q.four ((c b).1.disj.mono a.sub q.sub)
    xr wq (fun _ h => (mem_anchors.mp h).2) wr).1
  have ct := cross_swap_of_common m br cs.1 rx a xr wr (by
    intro S f h
    obtain ⟨z,hz⟩ := f.extendsTo
    have inc := inside _ (f.four.insert hz) (.inl (mem_insert_of_mem h))
    intro v hv
    exact wr v ((mem_union.mp (inc (mem_insert_of_mem hv))).resolve_right
      (fun k => Finset.disjoint_left.mp (c b).1.disj (f.sub hv) (q.sub k))))
  have same := (ordinary (two_records br e d xe xd)).mpr
    ⟨two_records br e d we wd,same_visit br cs.1 rx.1 ws ct⟩
  refine ⟨wq,same,ct,?_⟩
  have code (i) : P.tag G r x ∈ (P.rows G r (P.splitSix G r)).codes i ↔
      P.tag G r w ∈ (P.rows G r (P.splitSix G r)).codes i := by rw [same]
  rw [Rows.shortfall_swap (c b).1.disj rx.1 ws code]
  exact cs.2

#print axioms paired_swap
end ThreeEdges.Support.Policy
