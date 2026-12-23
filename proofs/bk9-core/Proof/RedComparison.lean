import FixedLabels

/-! # A red occurrence would force two additional linked neighbours -/

namespace BK9.V3.Slots.MovingFamily
open Finset SimpleGraph HighLabels BK9.V3.Partition
open scoped Classical
variable {A N V : Type*} [DecidableEq V] [Fintype V]
    {F : Restriction A N V} {G J I : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel J.Adj] [DecidableRel I.Adj]
    {s t : A} {S T W R : Finset V} {P Q : Finset (Finset V)}
    {l u v p x y : V} {X : N} (M : MovingFamily G F)

theorem red_comparison (labels : FixedLabels M)
    (here : M.occurs s J S P) (there : M.occurs t I W Q)
    (d : LowTriangle I W R l y) (red : insert y R ∈ Q)
    (label : insert p T ∈ P) (off : u ∉ insert p T)
    (us : u ∈ S) (vs : v ∈ S) (uv : u ≠ v) (ur : u ∈ R) (vr : v ∈ R)
    (xn : x ∈ F.family.pool X)
    (row : anchors J S u ⊆ ({p,x,l,v} : Finset V)) : False := by
  have w := (M.inputs here).witness
  have q := M.positions there
  have dis : Disjoint (insert p T) (insert y R) := by
    rcases labels here there label red with eq | h
    · exact (off (eq.symm ▸ mem_insert_of_mem ur)).elim
    · exact h
  have out (a) (ha : a ∈ insert y R) : a ≠ p ∧ a ≠ x ∧ a ≠ l := by
    refine ⟨fun eq => Finset.disjoint_left.mp dis (mem_insert_self ..) (eq ▸ ha),
      fun eq => q.fixed red (eq ▸ ha) xn,?_⟩
    intro eq
    have hit : l ∈ insert y R := eq ▸ ha
    exact (mem_insert.mp hit).elim d.ne d.x_out
  obtain ⟨sub,_,cl⟩ := (M.inputs there).labels.fours _ red
  have extra {a} (ha : a ∈ insert y R) (au : a ≠ u) (av : a ≠ v) :
      WitnessExtraContact G (F.H s) J S u a := by
    have fixed (k) : a ∉ F.family.pool k := q.fixed red ha
    have hi := (F.fixed_H fixed t s).mp (q.inside (sub ha))
    have e := (M.inputs there).witness.edges
    refine ⟨hi,e (cl _ (mem_insert_of_mem ur) _ ha au.symm),?_,
      .inr ⟨v,mem_erase.mpr ⟨uv.symm,vs⟩,e (cl _ ha _ (mem_insert_of_mem vr) av)⟩⟩
    intro hu
    obtain ⟨ap,ax,al⟩ := out _ ha
    have r := row hu
    simp only [mem_insert,mem_singleton] at r
    exact r.elim ap fun r => r.elim ax fun r => r.elim al av
  obtain ⟨g,gr,no⟩ := exists_mem_notMem_of_card_lt_card
    (show ({u,v} : Finset V).card < R.card by rw [card_pair uv,d.size]; decide)
  simp only [mem_insert,mem_singleton,not_or] at no
  obtain ⟨B,mn⟩ := M.primary s
  have eq := w.only_spare mn (M.bound _) us
    (extra (mem_insert_self ..) (fun e => d.y_out (e.symm ▸ ur)) (fun e => d.y_out (e.symm ▸ vr)))
    (extra (mem_insert_of_mem gr) no.1 no.2)
  exact d.y_out (eq ▸ gr)

end BK9.V3.Slots.MovingFamily
