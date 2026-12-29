import ReplayOrder

/-! # At least one of two returns contains a witness with four exits -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition Relation TwoExits
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t p : Sides V} {b : Bool}
    {x w q : V} {J F I : SimpleGraph V} [DecidableRel J.Adj]
    [DecidableRel F.Adj] [DecidableRel I.Adj]
    {W T B Y S A C : Finset V} {K : Holds V}

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) s)
    (d : P.Departure G r K s b x w J W)
    (next : (P.chosen G r).current K (exchange s b x w))
    (path : ReflTransGen (P.MoveAvoiding G r K b (W.erase x)) (exchange s b x w) t)
    (cur : (P.chosen G r).current K t) (f : Witness G (t b) F T)
    (other : P.Departure G r K s b x q J W)
    (after : (P.chosen G r).current K (exchange s b x q))
    (walk : ReflTransGen (P.MoveAvoiding G r K b (W.erase x)) (exchange s b x q) p)
    (now : (P.chosen G r).current K p) (j : Witness G (p b) I Y)
    (hit : (W.erase x ∩ T).Nonempty) (touch : (W.erase x ∩ Y).Nonempty)
    (few : exits G t b T T ≤ 3) (small : exits G p b Y Y ≤ 3)

variable (o : P.Offer G r K s b w W) (rival : P.Offer G r K s b q W)
    (diff : w ≠ q)
    (steps : ReflTransGen (P.MoveAvoiding G r K b (W.erase x)) (exchange t b w q) p)
    {R D Q : Finset V} (rd : P.Ready G r K s b R D Q)
    (hx : x ∈ R) (size : 3 ≤ R.card) (hw : w ∈ Q) (hq : q ∈ Q)
include m sel sink d next path cur f hit o rival other after diff rd hx size hw hq

include walk now j touch steps in
/-- Compare in both directions. The restored witness need only exist.
No estimate of its exits at the new position is needed. -/
theorem Ready.replay_square :
    (∃ H U, Witness G (t b) H U ∧ U ⊆ T ∧ 4 ≤ exits G t b U U) ∨
    (∃ H U, Witness G (p b) H U ∧ U ⊆ Y ∧ 4 ≤ exits G p b U U) := by
  classical
  by_contra bad
  have few : exits G t b T T ≤ 3 := by
    by_contra! big
    exact bad (.inl ⟨F,T,f,Subset.rfl,big⟩)
  have small : exits G p b Y Y ≤ 3 := by
    by_contra! big
    exact bad (.inr ⟨I,Y,j,Subset.rfl,big⟩)
  have wt := d.small_includes m sel sink next path cur f hit few
  have qy := other.small_includes m sel sink after walk now j touch small
  have colour : ColOn G ((T \ W.erase x).erase w) 4 := by
    by_contra no
    have sub : (T \ W.erase x).erase w ⊂ T :=
      ⟨(erase_subset ..).trans sdiff_subset,fun le => notMem_erase _ _ (le wt)⟩
    obtain ⟨H,U,k,ub,hi⟩ := inside_four m sel cur f sub no
    exact bad (.inl ⟨H,U,k,ub.trans sub.1,hi⟩)
  have colour' : ColOn G ((Y \ W.erase x).erase q) 4 := by
    by_contra no
    have sub : (Y \ W.erase x).erase q ⊂ Y :=
      ⟨(erase_subset ..).trans sdiff_subset,fun le => notMem_erase _ _ (le qy)⟩
    obtain ⟨H,U,k,ub,hi⟩ := inside_four m sel now j sub no
    exact bad (.inr ⟨H,U,k,ub.trans sub.1,hi⟩)
  have nest := rd.nested m sel sink d next path cur f other after walk now j hit touch few small
    hx size hw hq
  have le := nest.resolve_right
    (o.not_smaller m sel sink d next path cur f other after walk now j hit touch few rival diff
      steps colour qy)
  have restored := o.restore m sel sink d next path cur f other after few diff steps colour
  have back := rival.replay m sel sink other after d next diff.symm walk
  have last := (o.ready.domain.along m sel (d.return_path next back)).cur
  exact rival.not_smaller m sel sink other after walk now j d next back last restored touch hit small o
    diff.symm .refl colour' wt le

/-- Start at any first contact. Replaying it with the other spare
forces four exits in one of the two returning supports. -/
theorem Ready.four_on_return :
    (∃ H U, Witness G (t b) H U ∧ U ⊆ T ∧ 4 ≤ exits G t b U U) ∨
    ∃ p, ReflTransGen (P.MoveAvoiding G r K b (W.erase x)) (exchange t b w q) p ∧
      ∃ I Y, Witness G (p b) I Y ∧ (W.erase x ∩ Y).Nonempty ∧
        ∃ H U, Witness G (p b) H U ∧ U ⊆ Y ∧ 4 ≤ exits G p b U U := by
  classical
  have pre := o.replay m sel sink d next other after diff path
  obtain ⟨p,walk,tail,now,I,Y,j,touch⟩ := other.first_contact m sel sink after pre
  exact (rd.replay_square m sel sink d next path cur f other after walk now j hit touch o rival
    diff tail hx size hw hq).imp_right fun h => ⟨p,tail,I,Y,j,touch,h⟩

#print axioms Ready.replay_square
#print axioms Ready.four_on_return
end ThreeEdges.Support.Policy
