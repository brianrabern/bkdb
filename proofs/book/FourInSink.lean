import Bypass

/-! # Four exits somewhere in every sink with an offer -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition Relation TwoExits
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t p : Sides V} {b : Bool}
    {x w q : V} {J F I : SimpleGraph V} [DecidableRel J.Adj]
    [DecidableRel F.Adj] [DecidableRel I.Adj]
    {W T B Y S A C : Finset V} {K : Holds V}

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) s)
    (o : P.Offer G r K s b w W) (rival : P.Offer G r K s b q W)
    (d : P.Departure G r K s b x w J W)
    (next : (P.chosen G r).current K (exchange s b x w))
    (path : ReflTransGen (P.MoveAvoiding G r K b (W.erase x)) (exchange s b x w) t)
    (cur : (P.chosen G r).current K t) (f : Witness G (t b) F T)
    (other : P.Departure G r K s b x q J W)
    (after : (P.chosen G r).current K (exchange s b x q)) (diff : w ≠ q)

include m sel sink o d next path cur f other after diff rival
/-- A shared exterior costs four at the old boundary and two at the
new one. A bypass needs two old exits beyond the whole first cut. -/
theorem Offer.replay_alternative (defB : B = (T \ W.erase x).erase w)
    (wt : w ∈ T) (colour : ColOn G B 4) (col : ColOn G (W.erase x) 4) :
    let k := crossing G (W.erase x ∩ T) B
    let n := exits G s b W W
    let e := exits G t b T B
    k + 2 ≤ n ∨ (4 ≤ k + e ∧ (4 ≤ n ∨ k + 2 ≤ n + e)) := by
  classical
  intro k n e
  have pre := o.replay m sel sink d next other after diff path
  obtain ⟨p,walk,tail,now,I,Y,j,hit⟩ := other.first_contact m sel sink after pre
  by_cases miss : Disjoint B Y
  · exact .inl (o.bypass m sel sink rival d next path cur f other after diff defB tail now j hit col miss)
  have cover : T = insert w (W.erase x ∩ T) ∪ B := by
    rw [defB]
    ext z
    by_cases h : z = w
    · simp [h,wt]
    simp [h]; tauto
  refine .inr ⟨o.exterior_cut m sel sink d next path cur f other after diff defB cover colour
    tail now j miss,?_⟩
  by_cases big : 4 ≤ n
  · exact .inl big
  have qy := (rival.contact_cost m sel sink other after walk now j hit col (Nat.le_of_not_gt big)).1
  exact .inr (o.fresh_cut m sel sink rival d next path cur f other after diff defB tail now j hit qy colour)

/-- Every first return from a witness with at most three exits already
contains a witness with four. No assumption on the rival return walk. -/
theorem Offer.grow_three (touch : (W.erase x ∩ T).Nonempty)
    (col : ColOn G (W.erase x) 4) (few : exits G s b W W ≤ 3) :
    ∃ H U, Witness G (t b) H U ∧ U ⊆ T ∧ 4 ≤ exits G t b U U := by
  classical
  let B := (T \ W.erase x).erase w
  have sub : B ⊆ T := (erase_subset ..).trans sdiff_subset
  obtain ⟨wt,used,back⟩ := o.contact_cost m sel sink d next path cur f touch col few
  by_cases colour : ColOn G B 4
  case neg =>
    obtain ⟨H,U,k,ub,four⟩ := inside_four m sel cur f
      (show B ⊂ T from ⟨sub,fun le => notMem_erase _ _ (le wt)⟩) colour
    exact ⟨H,U,k,ub.trans sub,four⟩
  have more : 2 ≤ exits G t b T B := by
    have test := o.replay_alternative m sel sink rival d next path cur f other after diff
      (B := B) rfl wt colour col
    change 2 ≤ crossing G (W.erase x ∩ T) B at used
    dsimp only at test
    omega
  have dis : Disjoint (W.erase x ∩ T) B :=
    disjoint_sdiff.mono inter_subset_left (erase_subset ..)
  exact ⟨F,T,f,Subset.rfl,(Nat.add_le_add back more).trans (exits_add inter_subset_right sub dis)⟩

omit d next path cur f other after diff rival in
/-- Only an offer in a sink is needed. All bounds on the initial number
of exits and all colouring assumptions have been discharged. -/
theorem Offer.four_in_sink :
    ∃ t, ReflTransGen (P.Move G r K b) s t ∧
      ∃ H U, Witness G (t b) H U ∧ 4 ≤ exits G t b U U := by
  classical
  by_cases big : 4 ≤ exits G s b W W
  · exact ⟨s,.refl,o.graph,W,o.j,big⟩
  by_cases col : ColOn G (W.erase o.high) 4
  case neg =>
    obtain ⟨I,Y,j,_,four⟩ := inside_four m sel o.ready.domain.cur o.j
      ⟨erase_subset ..,fun h => notMem_erase _ _ (h o.first.1)⟩ col
    exact ⟨s,.refl,I,Y,j,four⟩
  have size := o.ready.size
  have many := o.size
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < (o.pool.erase w).card by
    rw [card_erase_of_mem o.spare]; omega)
  obtain ⟨diff,hq⟩ := mem_erase.mp hq
  let rival : P.Offer G r K s b q W := {o with spare := hq}
  obtain ⟨d,next⟩ := o.move_data m sel
  obtain ⟨e,after⟩ := rival.move_data m sel
  obtain ⟨t,path,_,cur,F,T,f,touch⟩ := d.first_contact m sel sink next .refl
  obtain ⟨H,U,k,_,four⟩ := o.grow_three m sel sink rival d next path cur f e after diff.symm
    touch col (Nat.le_of_not_gt big)
  exact ⟨t,d.return_path next path,H,U,k,four⟩

#print axioms Offer.replay_alternative
#print axioms Offer.grow_three
#print axioms Offer.four_in_sink
end ThreeEdges.Support.Policy
