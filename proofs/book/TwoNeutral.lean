import RivalContact

/-! # Two exits force four in the same sink -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition Relation TwoExits
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t p : Sides V} {b : Bool}
    {x w q : V} {W T B Y : Finset V}
    {J F I : SimpleGraph V} [DecidableRel J.Adj] [DecidableRel F.Adj] {K : Holds V}

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (o : P.Offer G r K s b w W)
include m sel o in
theorem Offer.move_data :
    P.Departure G r K s b o.high w o.graph W ∧
      (P.chosen G r).current K (exchange s b o.high w) := by
  have a := o.ready.domain
  have h := mem_union_left o.pool o.hrow
  have k := mem_union_left o.pool o.mrow
  have tr := a.trial m sel h (o.ready.here o.hrow) (mem_union_right _ o.spare) (o.ready.away o.spare)
  exact ⟨⟨a.cur,o.j,o.first.1,o.first.2.ge,tr.movable,tr.hit,
      ⟨o.mate,a.release _ k (o.ready.here o.mrow),a.adjacent sel h k o.ne⟩,o.safe⟩,tr.next⟩

variable (sink : Sink (P.Move G r K b) s)
    (d : P.Departure G r K s b x w J W)
    (next : (P.chosen G r).current K (exchange s b x w))
    (path : ReflTransGen (P.MoveAvoiding G r K b (W.erase x)) (exchange s b x w) t)
    (cur : (P.chosen G r).current K t) (f : Witness G (t b) F T)
    (other : P.Departure G r K s b x q J W)
    (after : (P.chosen G r).current K (exchange s b x q)) (diff : w ≠ q)
include m sel o sink d next path cur f other after diff

/-- After the replay, either the rival never touches B before returning,
or B pays for a four-edge cut without the edges to w. -/
theorem Offer.exterior_cut (defB : B = (T \ W.erase x).erase w)
    (cover : T = insert w (W.erase x ∩ T) ∪ B) (col : ColOn G B 4)
    (steps : ReflTransGen (P.MoveAvoiding G r K b (W.erase x)) (exchange t b w q) p)
    (now : (P.chosen G r).current K p) (j : Witness G (p b) I Y) (hit : ¬ Disjoint B Y) :
    4 ≤ crossing G (W.erase x ∩ T) B + exits G t b T B := by
  classical
  by_contra small
  have reach := d.return_path next path
  have ts := sink _ reach
  have terminal : Sink (P.Move G r K b) t := fun _ k => (sink _ (reach.trans k)).trans reach
  have sub : B ⊆ T := by rw [defB]; exact (erase_subset ..).trans sdiff_subset
  have pre := o.replay m sel sink d next other after diff path
  have initial : B ⊆ exchange t b w q b := by
    intro i ib
    have ne := (mem_erase.mp (defB.le ib)).1
    simp [exchange,ne,f.sub (sub ib)]
  obtain ⟨y,ry,xy⟩ := d.mate
  have yw := (d.all_contacts m ry.1 xy).1
  have wh := (d.meets m sel ry xy.ne.symm).mp xy
  have safe {l} (tail : ReflTransGen (P.MoveAvoiding G r K b (W.erase x)) (exchange t b w q) l)
      (atL : (P.chosen G r).current K l) (stay : B ⊆ l b)
      {H U} (k : Witness G (l b) H U) : Disjoint B U := by
    let _ := Classical.decRel H.Adj
    have away := other.parked_until m sel after (pre.trans tail) ry xy.ne.symm yw wh.symm o.away diff
    have walk := other.return_path after (pre.trans tail)
    by_contra bad
    refine small (rival_cut m sel cur f atL terminal (ts.trans walk) k stay sub cover ?_ col bad)
    intro i ih wi
    obtain ⟨ib,iu⟩ := mem_inter.mp ih
    have fix := (fixed_eq m sel sink reach).le
      ((d.cut_sub m sel sink next path cur f).2 _ (defB.le ib) wi)
    have out : i ∉ W := by
      intro iw
      have ne : i ≠ x := fun e => (mem_filter.mp fix).2 (e.symm ▸ d.source m)
      exact (mem_sdiff.mp (mem_of_mem_erase (defB.le ib))).2 (mem_erase.mpr ⟨ne,iw⟩)
    have one : ConnOn G {i} := by
      intro c hc a ha
      rw [mem_singleton.mp hc,mem_singleton.mp ha]
    exact Finset.disjoint_left.mp (o.absent m sel sink (singleton_subset_iff.mpr fix)
      one (mem_singleton_self _) out wi walk away k) (mem_singleton_self _) iu
  have stay : B ⊆ p b := by
    clear now j hit
    induction steps with
    | refl => exact initial
    | tail tail e ih =>
      obtain ⟨H,dec,U,g,i,k,rfl,_,_⟩ := e
      have dis := safe tail k.cur ih k.witness
      intro v vb
      have ne : v ≠ g := fun eq => Finset.disjoint_left.mp dis vb (eq ▸ k.mem)
      simp [exchange,ne,ih vb]
  exact hit (safe steps now stay j)

/-- Every first contact, for either spare, already contains a witness with four exits. -/
theorem Offer.four_at_contact (rival : P.Offer G r K s b q W)
    (touch : (W.erase x ∩ T).Nonempty)
    (col : ColOn G (W.erase x) 4) (few : exits G s b W W ≤ 2) :
    ∃ H U, Witness G (t b) H U ∧ U ⊆ T ∧ 4 ≤ exits G t b U U := by
  classical
  let S := W.erase x ∩ T
  let B := (T \ W.erase x).erase w
  obtain ⟨wt,cov,dis,pos,cut,edges⟩ := o.tight_contact m sel sink d next path cur f touch col few
  have sub : B ⊆ T := (erase_subset ..).trans sdiff_subset
  by_cases colour : ColOn G B 4
  case neg =>
    obtain ⟨H,U,k,ub,four⟩ := inside_four m sel cur f
      (show B ⊂ T from ⟨sub,fun le => notMem_erase _ _ (le wt)⟩) colour
    exact ⟨H,U,k,ub.trans sub,four⟩
  have prefixWalk := o.replay m sel sink d next other after diff path
  obtain ⟨p,walk,tail,now,I,Y,j,hit⟩ := other.first_contact m sel sink after prefixWalk
  obtain ⟨_,_,_,_,_,eq⟩ := rival.tight_contact m sel sink other after walk now j hit col few
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < (cutEdges F S B).card by rw [card_cutEdges,cut]; decide)
  have seen := mem_cutEdges.mp (eq.ge (edges.le he))
  have share : ¬ Disjoint B Y := not_disjoint_iff.mpr
    ⟨e.2,(mem_cutEdges.mp he).2.1,(mem_sdiff.mp (mem_of_mem_erase seen.2.1)).1⟩
  have cover : T = insert w S ∪ B := by rw [insert_union,← cov,insert_erase wt]
  have front := o.exterior_cut m sel sink d next path cur f other after diff rfl cover colour
    tail now j share
  change 4 ≤ crossing G S B + exits G t b T B at front
  have bound : crossing G S B ≤ 2 := by
    rw [← card_cutEdges]
    exact (card_le_card (d.cut_sub m sel sink next path cur f).1).trans
      (by rw [exitSet,card_cutEdges]; exact few)
  have back := d.back_exits m sel sink next path cur f wt cov dis touch pos cut
  have more : 2 ≤ exits G t b T B := by omega
  exact ⟨F,T,f,Subset.rfl,(Nat.add_le_add back more).trans (exits_add inter_subset_right sub dis)⟩

omit d next path cur f other after diff in
/-- No choice of return walk, no restriction on the targets, and no
assumption of minimality or inducedness of the witnesses. -/
theorem Offer.four_exits (few : exits G s b W W ≤ 2) :
    ∃ t, ReflTransGen (P.Move G r K b) s t ∧
      ∃ H U, Witness G (t b) H U ∧ 4 ≤ exits G t b U U := by
  classical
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
  obtain ⟨H,U,k,_,four⟩ := o.four_at_contact m sel sink d next path cur f e after diff.symm
    rival touch col few
  exact ⟨t,d.return_path next path,H,U,k,four⟩

#print axioms Offer.four_at_contact
#print axioms Offer.four_exits
end ThreeEdges.Support.Policy
