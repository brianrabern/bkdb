import TransportReserve
import AvoidSmall

/-! # A spare cannot be present when the old core is live -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.V3.Partition Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t : Sides V} {b : Bool} {K : Holds V}
    {C D A B Q R W T : Finset V} {v w x y z i : V}
    {J : SimpleGraph V} [DecidableRel J.Adj]

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) s)
    (path : ReflTransGen (P.Move G r K b) s t)
    (o : P.Offer G r K s b i W)

omit [DecidableRel J.Adj] in
include m sel sink path o in
/-- Any recurrence of the fixed part, however remote, keeps this spare away. -/
theorem Offer.excluded (j : Witness G (t b) J T)
    (eq : W ∩ fixed G s b = T ∩ fixed G t b) : i ∉ t b := by
  classical
  intro it
  have a := o.ready.domain
  have d := a.along m sel path
  have iu := mem_union_right o.row o.spare
  have xu := mem_union_left o.pool o.hrow
  have ri := d.release _ iu it
  have ix : i ≠ o.high := fun h => o.away (h.symm ▸ o.ready.here o.hrow)
  have xt : o.high ∈ t b := by
    by_contra away
    have tr := d.trial m sel iu it xu (((d.cur.1.1.1 b).2 _).resolve_left away)
    obtain ⟨v,vf,_,_,_,hv,_,vd,_,vs,_⟩ :=
      o.ready.qualifies m sel o.j o.first o.hrow ((show 1 < 3 by decide).trans_le o.size)
    have vw := ((o.move_data m sel).1.all_contacts m (mem_filter.mp vf).1 hv).1
    have vt := (mem_inter.mp (eq.le (mem_inter.mpr ⟨vw,vf⟩))).1
    have ne : v ≠ i := fun e => o.away (e ▸ (mem_filter.mp vf).1)
    exact o.ready.excludes m sel o.spare vd (tr.sees m sel j vt ne hv) vs o.j vw
  obtain ⟨p,q⟩ := sink_projection m sel sink path
  have e := q.edge _ xt (fun h => ((mem_filter.mp h).2 (d.release _ xu xt)).elim)
    _ it (fun h => ((mem_filter.mp h).2 ri).elim) (d.adjacent sel xu iu ix.symm)
  rw [q.pins _ xt (o.ready.here o.hrow)] at e
  have pi := ((o.move_data m sel).1.all_contacts m (q.maps _ it) e).1
  have inside : i ∈ T := (q.identifies m sel sink path a.cur d.cur o.j j eq).le
    (mem_shadow.mpr ⟨it,pi⟩)
  obtain ⟨u,k,v,l,ne⟩ := one_lt_card.mp
    ((show 1 < 2 by decide).trans_le (o.two_outside m sel))
  have out (z) (h : z ∈ anchors G (fixed G s b \ W) i) :
      z ∈ t b ∧ z ∉ T ∧ G.Adj i z := by
    obtain ⟨zz,adj⟩ := mem_anchors.mp h
    obtain ⟨zf,zw⟩ := mem_sdiff.mp zz
    have f := q.same.ge zf
    exact ⟨(mem_filter.mp f).1,fun zt =>
      zw (mem_inter.mp (eq.ge (mem_inter.mpr ⟨zt,f⟩))).1,adj⟩
  obtain ⟨ut,un,iu⟩ := out u k
  obtain ⟨vt,vn,iv⟩ := out v l
  exact ne (only_missing m d.cur j inside (fun h => (mem_filter.mp h).2 ri) ut un iu vt vn iv)

/-- A core has a minimal uncolourable realization at this very position. -/
theorem CoreAt.realise (c : CoreAt G t b D) :
    ∃ J T, Witness G (t b) J T ∧ T ∩ fixed G t b = D ∧ MinimalBad G T := by
  classical
  let X := slice G t b D
  let L := X.powerset.filter fun U => ¬ ColOn G U 4
  obtain ⟨T,k,low⟩ := exists_min_image L card
    ⟨X,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,c.bad⟩⟩
  obtain ⟨u,bad⟩ := mem_filter.mp k
  have sub := mem_powerset.mp u
  have h : MinimalBad G T := by
    refine ⟨bad,fun U l => ?_⟩
    by_contra no
    exact (card_lt_card l).not_ge (low U (mem_filter.mpr ⟨mem_powerset.mpr (l.1.trans sub),no⟩))
  obtain ⟨J,_,j⟩ := h.realise (sub.trans (show X ⊆ t b from
    union_subset sdiff_subset (c.sub.trans (filter_subset ..))))
  refine ⟨J,T,j,Subset.antisymm ?_ ?_,h⟩
  · exact fun _ v => (mem_union.mp (sub (mem_inter.mp v).1)).resolve_left
      fun l => (mem_sdiff.mp l).2 (mem_inter.mp v).2
  intro v vd
  refine mem_inter.mpr ⟨?_,c.sub vd⟩
  by_contra out
  apply bad
  apply colOn_of_subgraph (c.proper _ (erase_ssubset vd)) _ (fun _ _ _ _ e => e)
  intro y k
  exact (mem_union.mp (sub k)).elim (mem_union_left _) fun a =>
    mem_union_right _ (mem_erase.mpr ⟨fun e => out (e ▸ k),a⟩)

include m sel sink path o in
theorem Offer.away_when_live (eq : W ∩ fixed G s b = D) (c : CoreAt G t b D) : i ∉ t b := by
  obtain ⟨J,T,j,h,_⟩ := c.realise
  exact o.excluded m sel sink path j (eq.trans h.symm)

#print axioms Offer.excluded
#print axioms Offer.away_when_live
end ThreeEdges.Support.Policy
