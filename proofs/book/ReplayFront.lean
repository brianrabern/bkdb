import SpareContacts

/-! # A small exterior stays put through the entire rival walk -/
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
    (defB : B = (T \ W.erase x).erase w)
    (steps : ReflTransGen (P.MoveAvoiding G r K b (W.erase x)) (exchange t b w q) p)
    (now : (P.chosen G r).current K p) (j : Witness G (p b) I Y)
include m sel o sink d next path cur f other after diff defB

include steps now j in
/-- All previously seen vertices can be charged at once. The edges
from B going beyond the two witnesses cost actual exits out of T. -/
theorem Offer.pay_outer (stay : B ⊆ p b) (part : C ⊆ Y)
    (outside : Disjoint (W.erase x ∪ B) C) :
    crossing I (B ∩ Y) C ≤ exits G t b T B := by
  classical
  have reach := d.return_path next path
  have ts := sink _ reach
  have terminal : Sink (P.Move G r K b) t := fun _ k => (sink _ (reach.trans k)).trans reach
  have sub : B ⊆ T := by rw [defB]; exact (erase_subset ..).trans sdiff_subset
  have pre := o.replay m sel sink d next other after diff path
  have walk := other.return_path after (pre.trans steps)
  have away := other.rival_across m sel after (pre.trans steps) d diff.symm
  have full : T.erase w ⊆ W.erase x ∪ B := by
    rw [defB]
    intro i h
    by_cases k : i ∈ W.erase x
    · exact mem_union_left _ k
    exact mem_union_right _ (mem_erase.mpr ⟨(mem_erase.mp h).1,
      mem_sdiff.mpr ⟨mem_of_mem_erase h,k⟩⟩)
  have here := full.trans (union_subset (other.still_out m sel after (pre.trans steps)).2.2 stay)
  have out : Disjoint T C := by
    refine disjoint_left.mpr fun i it ic => ?_
    have ne : i ≠ w := fun eq => away (eq ▸ j.sub (part ic))
    exact disjoint_left.mp outside (full (mem_erase.mpr ⟨ne,it⟩)) ic
  refine beyond_cut m sel cur f now terminal (ts.trans walk) j here sub ?_ part out
  intro i ih wi
  obtain ⟨ib,iu⟩ := mem_inter.mp ih
  have fix := (fixed_eq m sel sink reach).le
    ((d.cut_sub m sel sink next path cur f).2 _ (defB.le ib) wi)
  have off : i ∉ W := by
    intro iw
    have ne : i ≠ x := fun e => (mem_filter.mp fix).2 (e.symm ▸ d.source m)
    exact (mem_sdiff.mp (mem_of_mem_erase (defB.le ib))).2 (mem_erase.mpr ⟨ne,iw⟩)
  have one : ConnOn G {i} := by
    intro c hc a ha
    rw [mem_singleton.mp hc,mem_singleton.mp ha]
  exact Finset.disjoint_left.mp (o.absent m sel sink (singleton_subset_iff.mpr fix)
    one (mem_singleton_self _) off wi walk away j) (mem_singleton_self _) iu

include steps in
/-- Before the rival touches the old remainder A, a witness meeting B
must pay for a whole critical cut from B alone. -/
theorem Offer.keep_outer (colour : ColOn G B 4) (few : exits G t b T B ≤ 3) :
    B ⊆ p b := by
  classical
  induction steps with
  | refl =>
    intro i h
    simp [exchange,(mem_erase.mp (defB.le h)).1,f.sub (mem_sdiff.mp
      (mem_of_mem_erase (defB.le h))).1]
  | tail tail e ih =>
    obtain ⟨H,dec,U,g,i,k,rfl,_,dis⟩ := e
    intro v vb
    have ne : v ≠ g := by
      intro eq
      have hit : (B ∩ U).Nonempty := ⟨v,mem_inter.mpr ⟨vb,eq.symm ▸ k.mem⟩⟩
      have proper : B ∩ U ⊂ U := ⟨inter_subset_right,fun le => k.witness.critical.bad
        (colOn_of_subgraph colour (le.trans inter_subset_left) (fun _ _ _ _ a => k.witness.edges a))⟩
      have lo := k.witness.critical.cut_sdiff proper hit
      have out : Disjoint (W.erase x ∪ B) (U \ (B ∩ U)) := by
        apply disjoint_union_left.mpr
        exact ⟨dis.mono_right sdiff_subset,disjoint_left.mpr fun _ h l =>
          (mem_sdiff.mp l).2 (mem_inter.mpr ⟨h,(mem_sdiff.mp l).1⟩)⟩
      have hi := o.pay_outer m sel sink d next path cur f other after diff defB
        tail k.cur k.witness ih sdiff_subset out
      omega
    simp [exchange,ne,ih vb]

#print axioms Offer.keep_outer
end ThreeEdges.Support.Policy
