import JointFamily

/-! # XIII §1. Triangle rows in the actual reference book and partition -/
namespace BK9.V3.Slots.MovingTerminal
open Finset SimpleGraph HighLabels BK9.V3.Partition
variable {A N : Type*} {V : Type} [DecidableEq V] [Fintype V]
    {F : Restriction A N V} {G J : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel J.Adj]
    {s t : A} {S T U W : Finset V} {P Q : Finset (Finset V)}
    {x y u : V} {X Y : N} {M : MovingFamily G F}
    (d : MovingTerminal M s J S P T x y X Y)
    (q : JointFamily M) (m : Reverse.Minimum G)
include d q m

theorem off (ut : u ∈ T) (t) : Off (q.state t).state.right u := by
  rw [q.frozen t s]
  exact d.off_label m (q.primary m s)
    (by rw [q.side]; exact (q.joint s).stage.tied.filled.flip)
    (q.well m s) (q.candidate_off X s x d.left) (q.candidate_off Y s y d.right) ut

theorem disjoint_book {I : SimpleGraph V} (occ : M.occurs t I W Q) (lab : U ∈ Q) :
    Disjoint U T := by
  obtain ⟨i,a,label⟩ := q.books occ _ lab
  exact disjoint_right.mpr fun _ h => d.off q m h t i U a label

theorem on_reference (ut : u ∈ T) : u ∈ q.reference.state.H := by
  have j := q.joint s
  apply (j.base.tied.filled u).resolve_left
  intro ub
  have mx : Histories.Mobile G q.p q.D q.reference x :=
    ⟨q.state s,j.path,q.side s ▸ (mem_inter.mp d.occupied).2⟩
  have my : Histories.Mobile G q.p q.D q.reference y :=
    ⟨q.state s,j.path,q.side s ▸ (mem_inter.mp d.swap.occupied).2⟩
  obtain ⟨I,c,xi⟩ := j.base.mobile_index m (q.old X d.left) mx
  obtain ⟨K,f,yk⟩ := j.base.mobile_index m (q.old Y d.right) my
  have fi := c.index m j.base
  have fk := f.index m j.base
  have ui := j.base.mobile_full m fi xi mx ub (d.adjacent ut).symm
  have uk := j.base.mobile_full m fk yk my ub (d.swap.adjacent ut).symm
  have eq : I = K := by_contra fun ne =>
    disjoint_left.mp (c.separate m fk ne) ui uk
  subst K
  exact (M.apart d.pair).2 (fi.four.isClique xi yk d.triangle.ne)

theorem no_initiation (ut : u ∈ T) {R : Finset V} (big : CompleteClass G R) (size : R.card = 7)
    (ur : u ∈ R) (gain : GainFive G (F.H s) u) (inside : anchors G (F.H s) u ⊆ S) : False := by
  have j := q.joint s
  have us := (mem_filter.mp (d.triangle.low ut)).1
  have uh := (q.full d.occurs).sub us
  rw [q.side] at gain inside
  have p := ((j.stage.tied.stable m).primary.flip.opposite (m.degree_le _) uh gain).2.1
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (anchors G (q.state s).state.B u).card by
    rw [p.card_eq]; decide)
  have old := j.first_extra m (q.actual d.occurs) us gain (.inl ⟨R,big,size,ur⟩) hv inside
  exact disjoint_left.mp (j.base.tied.stable m).primary.disj old (d.on_reference q m ut)

end BK9.V3.Slots.MovingTerminal
