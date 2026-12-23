import NineLarge

/-! # In a split six the second near-side vertex misses the centre -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {x y w z : V} {R Q D E : Finset V}
open BK9.V3
variable {J : SimpleGraph V} [DecidableRel J.Adj] {W X Y C T : Finset V}
    {K : Holds V} {u v : V}

variable {A B L U : Finset V} {a c : V} {F : SimpleGraph V} [DecidableRel F.Adj]

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (cur : (P.chosen G r).current K s) (rx : Release G (s b) x)
    (mob : P.mobile G s b x)
include m sel cur rx mob
local notation "opp" => anchors G (s (!b)) x
local notation "row" => P.rows G r (P.splitSix G r)
local notation "site" => (b,carrier G opp)
open LowTriangle

omit sel cur rx mob in
theorem outside_nine (j : Witness G (s b) J W) (nine : W.card = 9)
    (d : LowTriangle J W T x y) (aw : a ∈ W) (xa : J.Adj x a) (ad : a ∈ D)
    (near : ∀ v ∈ W, v ∈ D → v = x ∨ v = a) : a ∉ center G D := by
  have cl : G.IsNClique 3 T := ⟨fun _ h _ k ne => j.edges (d.clique _ h _ k ne),d.size⟩
  by_cases h : a ∈ T
  · have four := cl.insert (a := y) (fun _ i => j.edges (d.second _ i))
    have af : a ∈ insert y T := mem_insert_of_mem h
    apply outside_center m ad (four.erase_of_mem af) _ (fun _ i =>
      four.isClique af (mem_erase.mp i).2 (mem_erase.mp i).1.symm)
    apply Finset.disjoint_left.mpr
    intro v hv vd
    obtain ⟨va,i⟩ := mem_erase.mp hv
    rcases mem_insert.mp i with rfl | vt
    · exact d.ne.symm ((near _ d.hy vd).resolve_right va)
    exact (d.first v vt).ne.symm ((near _ (mem_filter.mp (d.low vt)).1 vd).resolve_right va)
  have ar : a ∈ rest W T x y := mem_sdiff.mpr ⟨aw,by
    simp [xa.ne.symm,show a ≠ y from fun e => d.missing (e ▸ xa),h]⟩
  have size := d.size_reduction j.critical
  rw [card_insert_of_notMem (d.reverse_join j.critical).x_out] at size
  have four : G.IsNClique 4 (rest W T x y) := ⟨fun _ i _ k ne =>
    j.edges (nine_clique d j.critical nine _ i _ k ne),by omega⟩
  apply outside_center m ad (four.erase_of_mem ar) _ (fun _ i =>
    four.isClique ar (mem_erase.mp i).2 (mem_erase.mp i).1.symm)
  apply Finset.disjoint_left.mpr
  intro v hv vd
  obtain ⟨va,i⟩ := mem_erase.mp hv
  exact (d.reverse_join j.critical).x_out (((near _ (mem_sdiff.mp i).1 vd).resolve_right va) ▸ i)

theorem central_trial (size : (carrier G opp).card = 6)
    (tri : Triangle G R (carrier G opp)) (eq : center G (carrier G opp) = R ∩ carrier G opp)
    (off : ∀ v ∈ carrier G opp, v ∉ opp → v ≠ x → v ∉ center G (carrier G opp)) :
    ∃ w, P.Trial G r K s b x w := by
  classical
  let D := carrier G opp
  let L := R ∩ D
  let I := L ∩ opp
  have q := rx.face m cur.1.1.1
  have far := (cur.1.1.1 b).1.disj
  have once {v} (vl : v ∈ L) (vq : v ∉ opp) : v = x :=
    by_contra fun ne => off _ (mem_inter.mp vl).2 vq ne (eq.ge vl)
  have many : 2 ≤ I.card := by
    have sub : L ⊆ insert x I := fun v vl => mem_insert.mpr (or_iff_not_imp_left.mpr
      (fun ne => mem_inter.mpr ⟨vl,by_contra fun no => ne (once vl no)⟩))
    have le := (card_le_card sub).trans (card_insert_le ..)
    have three : L.card = 3 := tri.three
    omega
  have allowed (w) (wi : w ∈ I) : w ∈ (row).inside s site := by
    obtain ⟨wl,wq⟩ := mem_inter.mp wi
    have cx : Completes G opp x := fun _ i => (mem_anchors.mp i).2
    have sub := insert_subset (mem_carrier.mpr (.inr cx)) (contained G opp)
    apply seat_of_allowed m sel cur rx mob wq _ (tri.permits m sub
      (q.four.insert cx) (mem_insert_of_mem wq))
    intro F fs f
    have wf : w ∈ F := by_contra fun no => (cur.1.1.1 b).1.left _
      (fun _ h => mem_of_mem_erase ((mem_insert.mp (fs h)).resolve_left (fun e => no (e ▸ h)))) f
    have low := tri.intersection m wl f wf
    have cut : F ∩ D ⊆ D \ (insert x opp).erase w := by
      intro v hv
      obtain ⟨vf,vd⟩ := mem_inter.mp hv
      refine mem_sdiff.mpr ⟨vd,fun e => ?_⟩
      obtain ⟨ne,vq⟩ := mem_erase.mp e
      obtain ⟨vx,vs⟩ := mem_erase.mp ((mem_insert.mp (fs vf)).resolve_left ne)
      exact Finset.disjoint_left.mp far vs (mem_anchors.mp ((mem_insert.mp vq).resolve_left vx)).1
    have le := card_le_card cut
    rw [card_sdiff_of_subset ((erase_subset ..).trans sub),
      card_erase_of_mem (mem_insert_of_mem wq),(q.four.insert cx).card_eq] at le
    change 3 ≤ (F ∩ D).card at low
    change (F ∩ D).card ≤ D.card - (5 - 1) at le
    change D.card = 6 at size
    omega
  let H := (row).index
  let code : Code V := .inl (site,true)
  have bit (v) (pl : P.Player G r v) (nm : P.name G r v = some site) :
      H v = code ↔ v ∈ L := by
    change P.tag G r v = code ↔ _
    simp [tag,index,pl,nm,size,splitSix,eq,L,D,code]
  have zone : ∀ v ∈ I, H v ∈ ({code} : Finset _) := by
    intro v vi
    obtain ⟨_,pl,n⟩ := (mem_pool _ _).mp (allowed _ vi)
    exact mem_singleton.mpr ((bit v pl n).mpr (mem_inter.mp vi).1)
  let S := (s b).filter fun v => H v ∈ ({code} : Finset _)
  have no : S ⊆ {x} := by
    intro v hv
    obtain ⟨vs,vc⟩ := mem_filter.mp hv
    have e := mem_singleton.mp vc
    have c : H v ∈ codes site := e.symm ▸ (in_codes.mpr ⟨rfl,.inr size⟩)
    obtain ⟨pl,n⟩ := (assigned (P.splitSix G r)).mp c
    exact mem_singleton.mpr (once ((bit v pl n).mp e) (fun k =>
      Finset.disjoint_left.mp far vs (mem_anchors.mp k).1))
  have n := supply (index := H) (b := b) (s := s) zone (Subset.refl S)
    (fun _ h => ⟨cur.2 _ _ h,fun k => System.unheld sel.rules m.degree_le cur
      sel.separated.realized.1 rx ((mem_singleton.mp (no k)) ▸ h)⟩) sel.separated.balanced
  change I.card + S.card ≤ (I.filter fun v => (v,!b) ∉ K).card + S.card + _ at n
  rw [card_singleton] at n
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (I.filter fun v => (v,!b) ∉ K).card by omega)
  exact ⟨v,seat_trial m sel cur rx mob (allowed _ (mem_filter.mp hv).1) (mem_filter.mp hv).2⟩


theorem six_trial (size : (carrier G opp).card = 6)
    (j : Witness G (s b) J W) (nine : W.card = 9) (d : LowTriangle J W T x y) :
    ∃ w, P.Trial G r K s b x w := by
  classical
  by_cases h : ∃ R, Triangle G R (carrier G opp)
  · have eq : center G (carrier G opp) = h.choose ∩ carrier G opp := by
      unfold center
      rw [dite_eq_left h]
    apply central_trial m sel cur rx mob size h.choose_spec eq
    intro a ad aq ax
    have q := rx.face m cur.1.1.1
    have cx : Completes G opp x := fun _ i => (mem_anchors.mp i).2
    have sub := insert_subset ad (insert_subset (mem_carrier.mpr (.inr cx)) (contained G opp))
    have id := eq_of_subset_of_card_le sub (by
      rw [size,card_insert_of_notMem (by simp [ax,aq]),(q.four.insert cx).card_eq])
    have e := release_sees m sel cur.1.1 rx _ ad ax
    have hs : a ∈ s b := ((cur.1.1.1 b).2 a).resolve_right (fun k => aq (mem_anchors.mpr ⟨k,e⟩))
    have hx := (d.tip_high j.critical (capJ m cur j)).1
    obtain ⟨aw,xa⟩ := mem_anchors.mp ((j.saturated (cur.1.1.1 b).1 (m.degree_le _) d.hx hx.2.ge).2.2.1.ge
      (mem_anchors.mpr ⟨hs,e⟩))
    apply outside_nine m j nine d aw xa ad
    intro v vw vd
    rcases mem_insert.mp (id.ge vd) with va | vq
    · exact .inr va
    exact .inl ((mem_insert.mp vq).resolve_right (fun k =>
      Finset.disjoint_left.mp (cur.1.1.1 b).1.disj (j.sub vw) (mem_anchors.mp k).1))
  have empty : center G (carrier G opp) = ∅ := by unfold center; rw [dite_eq_right h]
  obtain ⟨_,_,w,dom,xu,wu,ws⟩ := one_tag m sel cur rx mob size (by simp [empty])
  exact ⟨w,dom.trial m sel xu rx.1 wu ws⟩

omit rx mob in
theorem nine_trial (j : Witness G (s b) J W)
    (nine : W.card = 9) (none : slack G (s b) J W = ∅) (d : LowTriangle J W T x y) : ∃ w, P.Trial G r K s b x w := by
  classical
  have rel := release_high m cur j (d.tip_high j.critical (capJ m cur j)).1
  have move := mobile_of_clear m sel.best sel.backed cur.1.1 rel (clear_nine m sel cur j nine none d)
  by_cases size : (carrier G opp).card = 6
  · exact six_trial m sel cur rel move size j nine d
  exact unsplit_trial m sel cur rel move size (fun _ f => exposed m sel cur j nine none d f)

#print axioms nine_trial
end ThreeEdges.Support.Policy
