import RedComparison

/-! # The fixed rows at a full X, XV §5.1 -/

namespace BK9.V3.Slots.MarkedSide
open Finset SimpleGraph HighLabels BK9.V3.Partition Displays.WitnessPlacement
open scoped Classical
variable {A N V : Type*} [DecidableEq V] [Fintype V]
    {F : Restriction A N V} {G J I : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel J.Adj]
    {s t : A} {S U T W R : Finset V} {P Q : Finset (Finset V)}
    {p y x z a b c d g : V} {X Z D : N} {M : MovingFamily G F}
    (f : MarkedSide M s J S P U T p y x z a b c X Z)
    (e : EndPlacement M) (cx : c ∈ F.family.pool X)
include f

theorem a_off : a ∉ insert p T := by
  simp only [mem_insert,not_or]
  exact ⟨f.shape.pa.ne.symm,(f.shape.unmarked _ (by simp)).1⟩

theorem ah : a ∈ F.H s := (M.positions f.occurs).inside (mem_filter.mp f.shape.a_low).1

include e cx

theorem a_in_new [DecidableRel I.Adj] (occ : M.occurs t I W Q) (pair : LowTriangle I W R c d) :
    a ∈ R := by
  obtain ⟨sub,fix⟩ := M.pair_fixed occ pair s
  rw [e.full_contains f.left (f.cX cx) (f.x_full cx) pair.size sub
    (Finset.disjoint_left.mpr fun _ hu => fix _ hu X)]
  exact mem_sdiff.mpr ⟨mem_anchors.mpr ⟨f.ah,(M.inputs f.occurs).witness.edges f.shape.ac_adj.symm⟩,
    f.a_fixed e.separate cx X⟩

theorem not_red (labels : FixedLabels M) (uniq : M.PartnerUnique) :
    ¬ (M.displays uniq).red c := by
  intro red
  obtain ⟨t,I,inst,W,Q,R,d,occ,pair,label,_⟩ := M.red_rows uniq red s
  have za := (f.shape.x_case (f.xa_if_c cx)).1
  apply M.red_comparison labels f.occurs occ pair label f.shape.label f.a_off
    (mem_filter.mp f.shape.a_low).1 (mem_filter.mp f.shape.swap.a_low).1 f.shape.ab
    (f.a_in_new e cx occ pair) (f.swap.a_in_new e cx occ pair) f.right.2
  rw [f.shape.a_contacts f.shape.dz.1 f.shape.zp za]
  intro u hu
  simp only [mem_insert,mem_singleton] at hu ⊢
  tauto

theorem z_target [DecidableRel I.Adj] (occ : M.occurs t I W Q)
    (pair : LowTriangle I W R c d) (dd : d ∈ F.family.pool D)
    (uniq : M.PartnerUnique) :
    z ∉ F.H t ∧ GainFive G (F.H t) a := by
  have ar := f.a_in_new e cx occ pair
  have br := f.swap.a_in_new e cx occ pair
  have fixed := (M.pair_fixed occ pair s).2
  have w := (M.inputs f.occurs).witness
  have o := (M.inputs occ).witness
  have mem (i) (ir : i ∈ R) : i ≠ p := fun eq =>
    f.pc (eq ▸ o.edges (pair.first i ir).symm)
  have extra : WitnessExtraContact G (F.H t) I W a p := by
    refine ⟨f.p_fixed t,w.edges f.shape.pa.symm,?_,.inr ⟨b,
      mem_erase.mpr ⟨f.shape.ab.symm,(mem_filter.mp (pair.low br)).1⟩,w.edges f.shape.swap.pa⟩⟩
    intro h
    rw [pair.neighbors ar] at h
    have hit := (mem_erase.mp h).2
    rw [mem_insert,mem_insert] at hit
    exact hit.elim (fun eq => f.protected_fixed X (eq.symm ▸ cx)) fun k =>
      k.elim (fun eq => f.protected_fixed D (eq.symm ▸ dd)) fun r => mem _ r rfl
  obtain ⟨B,mn⟩ := M.primary t
  obtain ⟨gain,eq⟩ := o.spare mn (M.bound a) (mem_filter.mp (pair.low ar)).1 extra
  refine ⟨fun zh => ?_,gain⟩
  have za := (f.shape.x_case (f.xa_if_c cx)).1
  have hit : z ∈ anchors G (F.H t) a := mem_anchors.mpr ⟨zh,w.edges za.symm⟩
  rw [eq,mem_insert,pair.neighbors ar] at hit
  have m := (mem_erase.mp (hit.resolve_left f.shape.zp)).2
  rw [mem_insert,mem_insert] at m
  rcases m with zc | zd | zr
  · exact f.diff (Displays.pool_unique cx (zc ▸ f.right.2))
  · subst d
    have xeq := uniq Z z f.right.2 s t x c (M.reverse f.pair)
      (show M.pair t z c from ⟨I,_,W,Q,R,occ,pair.swap⟩)
    exact (f.xa_if_c cx).ne xeq
  · exact fixed _ zr Z f.right.2

end BK9.V3.Slots.MarkedSide
