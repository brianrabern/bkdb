import LabelTests

/-! # The three fixed rows at a hypothetical later terminal, XV §5.2 -/

namespace BK9.V3.Slots.MarkedSide
open Finset SimpleGraph HighLabels BK9.V3.Partition Displays.WitnessPlacement
open scoped Classical
variable {A N V : Type*} [DecidableEq V] [Fintype V]
    {F : Restriction A N V} {G J I : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel J.Adj]
    {s t : A} {S U T W R : Finset V} {P Q : Finset (Finset V)}
    {p y x z a b c d g : V} {X Z D : N} {M : MovingFamily G F}
    (f : MarkedSide M s J S P U T p y x z a b c X Z)
    (az : a ∈ F.family.pool Z)
include f

theorem phigh : HighAt J S p := by
  obtain ⟨B,h⟩ := M.primary s
  have w := (M.inputs f.occurs).witness
  exact f.shape.dp w.critical (w.critical_cap h M.bound)

include az

theorem three_rows (e : EndPlacement M) (sub : R ⊆ anchors G (F.H s) a)
    (three : R.card = 3) (np : p ∉ R) (nz : z ∉ R) : b ∈ R ∧ c ∈ R := by
  have w := (M.inputs f.occurs).witness
  have sub' : insert p (insert z R) ⊆ anchors G (F.H s) a :=
    insert_subset (mem_anchors.mpr ⟨f.p_fixed _,w.edges f.shape.pa.symm⟩)
      (insert_subset (mem_anchors.mpr ⟨w.sub f.shape.old.hy,w.edges (f.za_if_a az).symm⟩) sub)
  have eq := eq_of_subset_of_card_le sub' (by
    rw [card_insert_of_notMem (show p ∉ insert z R by simp [f.shape.zp.symm,np]),
      card_insert_of_notMem nz,three]
    exact e.five f.right (f.aZ az))
  have hb : b ∈ anchors G (F.H s) a := mem_anchors.mpr ⟨f.swap.ah,w.edges f.shape.ab_adj⟩
  have hc : c ∈ anchors G (F.H s) a :=
    mem_anchors.mpr ⟨w.sub (mem_filter.mp f.shape.c_low).1,w.edges f.shape.ac_adj⟩
  rw [← eq,mem_insert,mem_insert] at hb hc
  exact ⟨(hb.resolve_left f.shape.swap.pa.ne.symm).resolve_left f.shape.swap.right_ne,
    (hc.resolve_left (f.shape.low_ne (by simp) f.phigh)).resolve_left (f.shape.low_ne (by simp) f.shape.dz.1)⟩

variable [DecidableRel I.Adj] (occ : M.occurs t I W Q) (pair : LowTriangle I W R a d)
include occ pair

theorem outside_label (test : LabelTests M) : Disjoint (insert p T) R := by
  by_cases option : ∃ n, d ∈ F.family.pool n
  · obtain ⟨n,dn⟩ := option
    exact test.moving f.occurs f.shape.label occ pair az dn
  have i := M.inputs occ
  have mark : ∃ A ∈ Q, d ∈ A := by
    by_contra h
    obtain ⟨k,_,dk⟩ := i.moving (x := d)
      ⟨(M.tips occ pair).2,fun B hb db => h ⟨B,hb,db⟩⟩
    exact option ⟨k,dk⟩
  obtain ⟨A,hA,dA⟩ := mark
  obtain ⟨sub,sz,cl⟩ := i.labels.fours _ hA
  have eq := pair.swap.four_tip sub sz cl dA (M.tips occ pair).2.2.le
  rcases test.fixed f.occurs occ f.shape.label hA with same | dis
  · have inc : R ⊆ insert p T := by rw [same,eq]; exact subset_insert ..
    have no := test.misses f.occurs f.shape.label f.shape.fresh f.phigh (f.aZ az)
      ((M.inputs f.occurs).witness.edges f.shape.pa)
    have small : R ⊆ {p} := by
      intro r hr
      exact mem_singleton.mpr ((mem_insert.mp (inc hr)).resolve_right fun rt =>
        no _ rt (i.witness.edges (pair.first _ hr)))
    have := card_le_card small
    rw [pair.size,card_singleton] at this
    omega
  · rw [eq] at dis
    exact dis.mono_right (subset_insert ..)

theorem pair_rows (e : EndPlacement M) (test : LabelTests M) :
    b ∈ R ∧ c ∈ R := by
  obtain ⟨sub,fixed⟩ := M.pair_fixed occ pair s
  exact f.three_rows az e sub pair.size
    (Finset.disjoint_left.mp (f.outside_label az occ pair test) (mem_insert_self ..))
    (fun h => fixed z h Z f.right.2)

omit occ pair [DecidableRel I.Adj] in
theorem not_red_a (e : EndPlacement M) (test : LabelTests M) (uniq : M.PartnerUnique) :
    ¬ (M.displays uniq).red a := by
  intro red
  obtain ⟨t,I,inst,W,Q,R,d,occ,pair,label,_⟩ := M.red_rows uniq red s
  obtain ⟨br,cr⟩ := f.pair_rows az occ pair e test
  have w := (M.inputs f.occurs).witness
  rcases f.shape.z_case (f.za_if_a az) with ⟨_,zb⟩ | ⟨xb,_⟩
  · apply M.red_comparison test.fixed f.occurs occ pair label f.shape.label f.swap.a_off
      (mem_filter.mp f.shape.swap.a_low).1 (mem_filter.mp f.shape.c_low).1 f.shape.bc br cr f.right.2
    rw [f.shape.swap.a_contacts f.shape.dz.1 f.shape.zp zb]
    intro u hu
    simp only [mem_insert,mem_singleton] at hu ⊢
    tauto
  · apply M.red_comparison test.fixed f.occurs occ pair label f.shape.label f.swap.a_off
      (mem_filter.mp f.shape.swap.a_low).1 (mem_filter.mp f.shape.c_low).1 f.shape.bc br cr f.left.2
    rw [f.shape.swap.a_contacts f.shape.dx.1 f.shape.xp xb]
    intro u hu
    simp only [mem_insert,mem_singleton] at hu ⊢
    tauto

end BK9.V3.Slots.MarkedSide
