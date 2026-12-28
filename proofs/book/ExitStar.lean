import ShoreCapacity

/-! # The neighbours of a release before first return -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition Relation
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t : Sides V} {b : Bool}
    {x v z w y : V} {J F : SimpleGraph V} [DecidableRel J.Adj] [DecidableRel F.Adj]
    {W T A : Finset V} {K : Holds V}

/-- The particular witness authorizing this step avoids the old shore. -/
def MoveAvoiding (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : Sides V) (K : Holds V) (b : Bool) (A : Finset V) (s t : Sides V) :=
  ∃ (J : SimpleGraph V) (_ : DecidableRel J.Adj), ∃ W x w,
    P.Departure G r K s b x w J W ∧ t = exchange s b x w ∧
      (P.chosen G r).current K t ∧ Disjoint A W

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
include m sel

theorem quiet_star (path : ReflTransGen (P.MoveAvoiding G r K b A) s t)
    (va : v ∈ A) (rv : Release G (s b) v) :
    Release G (t b) v ∧ anchors G (t b) v = anchors G (s b) v := by
  induction path with
  | refl => exact ⟨rv,rfl⟩
  | tail _ step ih =>
    obtain ⟨J,dec,W,x,w,d,rfl,next,dis⟩ := step
    have out : v ∉ W := Finset.disjoint_left.mp dis va
    have ne : v ≠ x := fun eq => out (eq.symm ▸ d.mem)
    have nx : ¬ G.Adj x v := fun e => out (d.all_contacts m ih.1.1 e).1
    have nw : ¬ G.Adj w v := fun e => nx ((d.meets m sel ih.1 ne).mpr e)
    refine ⟨d.persists m sel next ih.1 ne,Eq.trans ?_ ih.2⟩
    ext u
    simp only [mem_anchors,exchange,↓reduceIte,mem_insert,mem_erase]
    have := fun h : G.Adj v w => nw h.symm
    have := fun h : G.Adj v x => nx h.symm
    grind

namespace Departure
variable (d : P.Departure G r K s b x w J W)
    (next : (P.chosen G r).current K (exchange s b x w))
    (path : ReflTransGen (P.MoveAvoiding G r K b (W.erase x)) (exchange s b x w) t)
    (sink : Sink (P.Move G r K b) s)
    (va : v ∈ W.erase x) (rv : Release G (s b) v)
    (zt : z ∈ t b) (vz : G.Adj v z) (out : z ∉ insert w (W.erase x))
omit m sel in
private theorem return_path (d : P.Departure G r K s b x w J W)
    (next : (P.chosen G r).current K (exchange s b x w))
    (path : ReflTransGen (P.MoveAvoiding G r K b (W.erase x)) (exchange s b x w) t) :
    ReflTransGen (P.Move G r K b) s t := by
  apply ReflTransGen.trans (ReflTransGen.single (show P.Move G r K b s (exchange s b x w) from
      ⟨J,_,W,x,w,d,rfl,next⟩))
  refine ReflTransGen.mono ?_ _ _ path
  rintro a c ⟨I,dec,U,i,j,e,h,k,_⟩
  exact ⟨I,dec,U,i,j,e,h,k⟩

include d next path va rv zt vz out

/-- Every exit leads to an old exterior neighbour. -/
theorem old_exit : z ∈ s b ∧ z ∉ W := by
  have star := (quiet_star m sel path va (d.persists m sel next rv (mem_erase.mp va).1)).2
  have hit := (mem_anchors.mp (star.le (mem_anchors.mpr ⟨zt,vz⟩))).1
  simp only [exchange,↓reduceIte,mem_insert,mem_erase] at hit
  simp only [mem_insert,mem_erase,not_or] at out
  have k := hit.resolve_left out.1
  exact ⟨k.2,fun h => out.2 ⟨k.1,h⟩⟩

include sink
/-- A release next to an old high can exit only through a fixed vertex. -/
theorem exit_fixed (yw : y ∈ W) (high : 5 ≤ degIn J W y) (yv : G.Adj y v) :
    z ∈ fixed G s b ∧ z ∈ fixed G t b := by
  classical
  obtain ⟨zs,zw⟩ := d.old_exit m sel next path va rv zt vz out
  have old : z ∈ fixed G s b := by
    apply mem_filter.mpr
    refine ⟨zs,fun rz => ?_⟩
    have sat := d.witness.saturated (d.cur.1.1.1 b).1 (m.degree_le _) yw high
    have ry : Release G (s b) y := ⟨d.witness.sub yw,sat.1⟩
    have same := (sel.separated.common s d.cur b y v ry rv yv).trans
      (sel.separated.common s d.cur b v z rv rz vz)
    have yz := release_sees m sel d.cur.1.1 ry z
      (mem_carrier.mpr (.inr fun _ h => (mem_anchors.mp (same.le h)).2))
      (fun e => zw (e.symm ▸ yw))
    exact zw (mem_anchors.mp (sat.2.2.1.ge (mem_anchors.mpr ⟨zs,yz⟩))).1
  exact ⟨old,(fixed_eq m sel sink (d.return_path next path)).ge old⟩

/-- A high target takes every old release neighbour of its source along
with it. None can be high in the old witness. -/
theorem high_target (p : Primary G (t b) A) (f : Witness G (t b) F T)
    (inT : z ∈ T) (hi : 5 ≤ degIn F T z)
    (yw : y ∈ W) (ry : Release G (s b) y) (yv : G.Adj y v) :
    degIn J W y = 4 ∧ y ∈ W.erase x ∩ T ∧ F.Adj z y := by
  classical
  have sat := f.saturated p (m.degree_le _) inT hi
  have rz : Release G (t b) z := ⟨zt,sat.1⟩
  have low : ¬ 5 ≤ degIn J W y := fun high =>
    (mem_filter.mp (d.exit_fixed m sel next path sink va rv zt vz out yw high yv).2).2 rz
  have ne : y ≠ x := fun e => low (e.symm ▸ d.high)
  have ya := mem_erase.mpr ⟨ne,yw⟩
  have rt := (quiet_star m sel path ya (d.persists m sel next ry ne)).1
  obtain ⟨zs,zw⟩ := d.old_exit m sel next path va rv zt vz out
  have rz₀ : Release G (s b) z := by
    by_contra no
    exact (mem_filter.mp ((fixed_eq m sel sink (d.return_path next path)).ge
      (mem_filter.mpr ⟨zs,no⟩))).2 rz
  have same := (sel.separated.common s d.cur b z v rz₀ rv vz.symm).trans
    (sel.separated.common s d.cur b v y rv ry yv.symm)
  have zy := release_sees m sel d.cur.1.1 rz₀ y
    (mem_carrier.mpr (.inr fun _ h => (mem_anchors.mp (same.le h)).2))
    (fun e => zw (e ▸ yw))
  obtain ⟨yt,adj⟩ := mem_anchors.mp (sat.2.2.1.ge (mem_anchors.mpr ⟨rt.1,zy⟩))
  have := d.witness.critical.min_degree yw
  exact ⟨by omega,mem_inter.mpr ⟨ya,yt⟩,adj⟩

/-- A fixed target cannot be the common end of all exits, since deleting
it together with w would disconnect the returning critical graph. -/
theorem other_target (yw : y ∈ W) (high : 5 ≤ degIn J W y) (yv : G.Adj y v)
    (p : Primary G (t b) A) (f : Witness G (t b) F T)
    (vt : v ∈ T) (wt : w ∈ T) (inT : z ∈ T) (vw : v ≠ w)
    (few : degIn F (W.erase x ∩ T) z ≤ 2) :
    ∃ a ∈ W.erase x ∩ T, ∃ u ∈ T, u ∉ insert z (insert w (W.erase x)) ∧ F.Adj a u := by
  classical
  have fix := (d.exit_fixed m sel next path sink va rv zt vz out yw high yv).2
  have zw : z ≠ w := fun e => out (mem_insert.mpr (.inl e))
  have conn := low_connected m p f wt inT zw (mem_filter.mp fix).2
  by_contra! no
  let D := (W.erase x) ∩ (T.erase w).erase z
  have cl : Closed F ((T.erase w).erase z) D := by
    intro a ha u hu adj
    have at' := mem_of_mem_erase (mem_of_mem_erase (mem_inter.mp ha).2)
    have ut := mem_of_mem_erase (mem_of_mem_erase hu)
    refine mem_inter.mpr ⟨?_,hu⟩
    by_contra miss
    exact no a (mem_inter.mpr ⟨(mem_inter.mp ha).1,at'⟩) u ut
      (by simp [miss,(mem_erase.mp hu).1,(mem_erase.mp (mem_of_mem_erase hu)).1]) adj
  have vd : v ∈ D := mem_inter.mpr ⟨va,mem_erase.mpr ⟨vz.ne,mem_erase.mpr ⟨vw,vt⟩⟩⟩
  have le := card_insert_le w (anchors F (W.erase x ∩ T) z)
  have min := f.critical.min_degree inT
  unfold degIn at min few
  obtain ⟨u,hu,off⟩ := exists_mem_notMem_of_card_lt_card
    (show (insert w (anchors F (W.erase x ∩ T) z)).card < (anchors F T z).card by omega)
  obtain ⟨ut,zu⟩ := mem_anchors.mp hu
  have uo : u ∉ insert z (insert w (W.erase x)) := by
    intro h
    rcases mem_insert.mp h with e | k
    · exact zu.ne.symm e
    apply off
    rcases mem_insert.mp k with e | i
    · exact mem_insert.mpr (.inl e)
    exact mem_insert_of_mem (mem_anchors.mpr ⟨mem_inter.mpr ⟨i,ut⟩,zu⟩)
  simp only [mem_insert,not_or] at uo
  have sub := conn_in_closed conn le_rfl Subset.rfl cl
    (not_disjoint_iff.mpr ⟨v,vd,(mem_inter.mp vd).2⟩)
  exact uo.2.2 (mem_inter.mp (sub (mem_erase.mpr ⟨uo.1,mem_erase.mpr ⟨uo.2.1,ut⟩⟩))).1

end Departure
#print axioms quiet_star
#print axioms Departure.high_target
#print axioms Departure.other_target
end ThreeEdges.Support.Policy
