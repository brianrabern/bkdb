import LastTransfer

/-! # The fifth contact at the old low c, XV §5.3 -/

namespace BK9.V3.Slots.MarkedSide
open Finset SimpleGraph HighLabels BK9.V3.Partition
open scoped Classical
variable {A N V : Type*} [DecidableEq V] [Fintype V]
    {F : Restriction A N V} {G J I : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel J.Adj] [DecidableRel I.Adj]
    {s t : A} {S T U W : Finset V} {P Q : Finset (Finset V)}
    {p y x z a b c j i h v w g : V} {X Z : N} {M : MovingFamily G F}
    (f : MarkedSide M s J S P U T p y x z a b c X Z)
    (eq : F.family.occupied s Z = {z,a}) (test : LabelTests M)
    (d : PlainWitness M t I W Q a j i h v w Z)
include f eq

omit [DecidableRel I.Adj] in
theorem spare_c (fixed : ∀ n, g ∉ F.family.pool n) (gh : g ∈ F.H s)
    (cg : G.Adj c g) (ag : G.Adj a g) (gb : g ≠ b) :
    GainFive G (F.H s) c ∧ anchors G (F.H s) c = insert g (anchors J S c) := by
  have w := (M.inputs f.occurs).witness
  obtain ⟨B,mn⟩ := M.primary s
  have ga : g ≠ a := ag.ne.symm
  have no {n i} (hi : i ∈ F.family.pool n) : g ≠ i := fun e => fixed n (e.symm ▸ hi)
  have fresh : g ∉ anchors J S c := by
    rcases f.shape.z_case (f.za_if_a (last_a eq)) with ⟨xc,_⟩ | ⟨_,zc⟩
    · rw [f.shape.c_contacts f.shape.dx.1 f.shape.left.ne xc]
      simp [ga,gb,no (show x ∈ F.family.pool X from f.left.2),no (show y ∈ F.family.pool X from f.mate.2)]
    · rw [f.shape.c_contacts f.shape.dz.1 f.shape.right.symm zc]
      simp [ga,gb,no (show z ∈ F.family.pool Z from f.right.2),no (show y ∈ F.family.pool X from f.mate.2)]
  exact w.spare mn (M.bound _) (mem_filter.mp f.shape.c_low).1 ⟨gh,cg,fresh,
    .inr ⟨a,mem_erase.mpr ⟨f.shape.ac,(mem_filter.mp f.shape.a_low).1⟩,ag.symm⟩⟩

include test d

theorem not_v (cv : c = v) : False := by
  have q := (M.inputs d.occurs).witness
  have wh := (F.fixed_H d.fixed_w t s).mp (q.sub (mem_filter.mp d.low_w).1)
  have cw := cv.symm ▸ d.vw
  have spare := (f.spare_c eq d.fixed_w wh (q.edges cw) (q.edges d.aw)
    (f.avoid_old eq test d).2.2.2).2
  obtain ⟨Q',label,iq⟩ := (mem_protected.mp d.protected_tip).2
  have off (n) : i ∉ F.family.pool n := (M.positions d.occurs).fixed label iq
  have ih := (F.fixed_H off t s).mp (q.sub (mem_protected.mp d.protected_tip).1.1)
  have ic : G.Adj i c := cv.symm ▸ q.edges d.iv
  have hit : i ∈ anchors G (F.H s) c := mem_anchors.mpr ⟨ih,ic.symm⟩
  have no {n k} (hk : k ∈ F.family.pool n) : i ≠ k := fun h => off n (h.symm ▸ hk)
  have iw : i ≠ w := fun h => d.ia (h.symm ▸ d.aw.symm)
  have ib : i ≠ b := by
    intro h
    have mem : b ∈ anchors I W a := by
      rw [M.high_contacts d.occurs d.high]
      exact mem_anchors.mpr ⟨(F.fixed_H (f.last_b_fixed eq) s t).mp f.swap.ah,
        (M.inputs f.occurs).witness.edges f.shape.ab_adj⟩
    exact d.ia (h.symm ▸ (mem_anchors.mp mem).2.symm)
  rw [spare] at hit
  have hc := (mem_insert.mp hit).resolve_left iw
  rcases f.shape.z_case (f.za_if_a (last_a eq)) with ⟨xc,_⟩ | ⟨_,zc⟩
  · rw [f.shape.c_contacts f.shape.dx.1 f.shape.left.ne xc] at hc
    simp [ib,no (last_a eq),no (show x ∈ F.family.pool X from f.left.2),
      no (show y ∈ F.family.pool X from f.mate.2)] at hc
  · rw [f.shape.c_contacts f.shape.dz.1 f.shape.right.symm zc] at hc
    simp [ib,no (last_a eq),no (show z ∈ F.family.pool Z from f.right.2),
      no (show y ∈ F.family.pool X from f.mate.2)] at hc

theorem not_w (e : LaterComparisons M) (uniq : M.PartnerUnique)
    (ord : (F.site Z).seven = false) (cw : c = w) : False := by
  have q := (M.inputs d.occurs).witness
  have vh := (F.fixed_H d.fixed_v t s).mp (q.sub (mem_filter.mp d.low_v).1)
  have cv : I.Adj c v := cw.symm ▸ d.vw.symm
  have gain := (f.spare_c eq d.fixed_v vh (q.edges cv) (q.edges d.av)
    (f.avoid_old eq test d).2.2.1).1
  have off (n) : i ∉ F.family.pool n := by
    obtain ⟨Q',label,iq⟩ := (mem_protected.mp d.protected_tip).2
    exact (M.positions d.occurs).fixed label iq
  have red : (M.displays uniq).red h := ⟨i,⟨t,d.red⟩,off⟩
  have no : h ∉ F.H s := by
    intro hh
    have mem : h ∈ F.family.occupied s Z := mem_inter.mpr ⟨d.hn,hh⟩
    rw [eq,mem_insert,mem_singleton] at mem
    rcases mem with hz | ha
    · subst h
      exact off X ((uniq Z z f.right.2 s t x i (M.reverse f.pair) d.red) ▸ f.left.2)
    · exact f.not_red_a (last_a eq) e.toEndPlacement test uniq (ha ▸ red)
  have ch := (M.positions f.occurs).inside (mem_filter.mp f.shape.c_low).1
  have fixed := f.c_fixed e.separate (last_a eq)
  have hc : I.Adj h c := cw.symm ▸ d.hw
  have evidence : OffLabelEvidence M c := by
    have ay := f.shape.low_ne (show a ∈ ({a,b,c} : Finset V) by simp) f.shape.dy.1
    have yo := F.family.high_mem _ _ _ f.mate
    have ao := f.aZ (last_a eq)
    rcases f.shape.z_case (f.za_if_a (last_a eq)) with ⟨xc,_⟩ | ⟨_,zc⟩
    · exact .three f.occurs f.shape.c_low ay f.shape.left_ne f.shape.left.ne.symm
        ao yo (F.family.high_mem _ _ _ f.left) f.shape.ac_adj.symm f.shape.yc.symm xc.symm
    exact .three f.occurs f.shape.c_low ay f.shape.right_ne f.shape.right
      ao yo (F.family.high_mem _ _ _ f.right) f.shape.ac_adj.symm f.shape.yc.symm zc.symm
  have cz := e.opposite_at ch fixed gain d.hn no (q.edges hc.symm) evidence
  have sat := M.carrier_full f.right (by
    rw [← F.family.size s,eq,card_pair (f.za_if_a (last_a eq)).ne,ord]
    rfl)
  have mem : c ∈ F.family.occupied s Z := by rw [sat]; exact mem_inter.mpr ⟨cz,ch⟩
  exact fixed Z (F.family.within s Z mem)

omit d [DecidableRel I.Adj] in
theorem not_plain (e : LaterComparisons M) (uniq : M.PartnerUnique)
    (ord : (F.site Z).seven = false) : ¬ M.plain Z a := by
  intro plain
  obtain ⟨t,I,inst,W,Q,j,i,h,v,w,d⟩ := MovingFamily.plain_witness plain
  exact (f.old_c eq test d e.toEndPlacement).elim (f.not_v eq test d)
    (f.not_w eq test d e uniq ord)

end BK9.V3.Slots.MarkedSide
