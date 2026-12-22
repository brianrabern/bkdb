import PlainWitness

/-! # Identifying which fixed contacts can be v and w, XV §5.3 -/

namespace BK9.V3.Slots.MarkedSide
open Finset SimpleGraph HighLabels BK9.V3.Partition
open scoped Classical
variable {A N V : Type*} [DecidableEq V] [Fintype V]
    {F : Restriction A N V} {G J I : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel J.Adj] [DecidableRel I.Adj]
    {s t : A} {S T U W : Finset V} {P Q : Finset (Finset V)}
    {p y x z a b c j i h v w : V} {X Z : N} {M : MovingFamily G F}
    (f : MarkedSide M s J S P U T p y x z a b c X Z)
    (eq : F.family.occupied s Z = {z,a}) (test : LabelTests M)
    (d : PlainWitness M t I W Q a j i h v w Z)
include f eq

omit [DecidableRel I.Adj] in
theorem last_b_fixed : ∀ n, b ∉ F.family.pool n := by
  intro n bn
  have zn := f.swap.member_a bn
  subst n
  have mem := f.swap.aZ bn
  rw [eq,mem_insert,mem_singleton] at mem
  exact mem.elim f.shape.swap.right_ne f.shape.ab.symm

omit [DecidableRel I.Adj] in
omit [Fintype V] [DecidableRel G.Adj] [DecidableRel J.Adj] f in
theorem last_a : a ∈ F.family.pool Z :=
  F.family.within s Z (by rw [eq]; simp)

include test d

theorem avoid_old : v ≠ p ∧ w ≠ p ∧ v ≠ b ∧ w ≠ b := by
  have o := (M.inputs f.occurs).witness
  have high := f.still_high (last_a eq) test d.occurs d.high
  have vp : v ≠ p := by
    rintro rfl
    have := high.2
    have := (mem_filter.mp d.low_v).2
    omega
  have wp : w ≠ p := by
    rintro rfl
    have := high.2
    have := (mem_filter.mp d.low_w).2
    omega
  have bh := (F.fixed_H (f.last_b_fixed eq) s t).mp f.swap.ah
  have pb : b ∈ anchors I W p := by
    rw [M.high_contacts d.occurs high]
    exact mem_anchors.mpr ⟨bh,o.edges f.shape.swap.pa⟩
  have hit : p ∈ anchors I W b :=
    mem_anchors.mpr ⟨high.1,(mem_anchors.mp pb).2.symm⟩
  have ap : I.Adj p a := by
    have m : p ∈ anchors I W a := by
      rw [M.high_contacts d.occurs d.high]
      exact mem_anchors.mpr ⟨f.p_fixed t,o.edges f.shape.pa.symm⟩
    exact (mem_anchors.mp m).2.symm
  obtain ⟨k,_,jk⟩ := (M.positions d.occurs).moving d.other
  have pj : p ≠ j := fun e => f.protected_fixed k (e.symm ▸ jk)
  refine ⟨vp,wp,?_,?_⟩
  · intro vb
    have mem := d.first (vb.symm ▸ hit)
    simp only [mem_insert,mem_singleton] at mem
    exact mem.elim ap.ne fun g => g.elim pj fun k => k.elim (fun pi => d.ia (pi ▸ ap)) wp.symm
  · intro wb
    have mem := d.second (wb.symm ▸ hit)
    simp only [mem_insert,mem_singleton] at mem
    exact mem.elim ap.ne fun g => g.elim pj fun k =>
      k.elim (fun ph => f.protected_fixed Z (ph.symm ▸ d.hn)) vp.symm

theorem old_c (e : EndPlacement M) : c = v ∨ c = w := by
  have az := last_a eq
  obtain ⟨vp,wp,vb,wb⟩ := f.avoid_old eq test d
  have o := (M.inputs f.occurs).witness
  have q := (M.inputs d.occurs).witness
  have vz : v ≠ z := fun e => d.fixed_v Z (e.symm ▸ f.right.2)
  have wz : w ≠ z := fun e => d.fixed_w Z (e.symm ▸ f.right.2)
  have vh := (F.fixed_H d.fixed_v t s).mp (q.sub (mem_filter.mp d.low_v).1)
  have wh := (F.fixed_H d.fixed_w t s).mp (q.sub (mem_filter.mp d.low_w).1)
  let A := anchors G (F.H s) a
  have sub : ({p,z,b,v,w} : Finset V) ⊆ A :=
    insert_subset (mem_anchors.mpr ⟨f.p_fixed s,o.edges f.shape.pa.symm⟩)
      (insert_subset (mem_anchors.mpr ⟨o.sub f.shape.old.hy,o.edges (f.za_if_a az).symm⟩)
        (insert_subset (mem_anchors.mpr ⟨f.swap.ah,o.edges f.shape.ab_adj⟩)
          (insert_subset (mem_anchors.mpr ⟨vh,q.edges d.av⟩)
            (singleton_subset_iff.mpr (mem_anchors.mpr ⟨wh,q.edges d.aw⟩)))))
  have equal := eq_of_subset_of_card_le sub (by
    have out : p ∉ ({z,b,v,w} : Finset V) := by
      simp [f.shape.zp.symm,f.shape.swap.pa.ne,vp.symm,wp.symm]
    rw [card_insert_of_notMem out,card_eq_four.mpr ⟨_,_,_,_,f.shape.swap.right_ne.symm,
      vz.symm,wz.symm,vb.symm,wb.symm,d.vw.ne,rfl⟩]
    exact e.five f.right (f.aZ az))
  have hit : c ∈ A := mem_anchors.mpr ⟨o.sub (mem_filter.mp f.shape.c_low).1,o.edges f.shape.ac_adj⟩
  rw [← equal] at hit
  simp only [mem_insert,mem_singleton] at hit
  exact ((hit.resolve_left (f.shape.low_ne (by simp) f.phigh)).resolve_left
    (f.shape.low_ne (by simp) f.shape.dz.1)).resolve_left f.shape.bc.symm

end BK9.V3.Slots.MarkedSide
