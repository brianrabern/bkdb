import ExteriorLows
import LowComplement

/-! # All immediate returns take the same exterior components -/
namespace ThreeEdges.Support.Policy.Offer
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.V3.Partition Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool} {K : Holds V}
    {Y W D U S T R B : Finset V} {w i j z u : V}
    {J L : SimpleGraph V} [DecidableRel J.Adj] [DecidableRel L.Adj]
    {o : P.Offer G r K s b w W}

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) s)
    (a : o.Erasure S D) (f : o.ReturnOn S i J T)

include m sel sink a f

/-- Every component used by the return after erasure is attached to D
since the witness stays connected on deleting the replacement. -/
theorem ReturnOn.attachment (h : Component G (S \ D) U) (zu : z ∈ U) (zt : z ∈ T) :
    ∃ v ∈ D, ∃ y ∈ U, G.Adj v y := by
  have del : i ∉ U := fun k => (o.sibling i f.spare).away
    (mem_of_mem_erase (a.here (mem_sdiff.mp (h.sub k)).1))
  have sub : U ∩ T ⊆ T.erase i := fun y l => mem_erase.mpr
    ⟨fun e => del (e ▸ (mem_inter.mp l).1),(mem_inter.mp l).2⟩
  obtain ⟨v,d⟩ := a.ne
  have vt := mem_erase.mpr
    ⟨show v ≠ i from fun e => (o.sibling i f.spare).away
      (e ▸ mem_of_mem_erase (a.here (a.sub d))),f.contains m sel sink a d⟩
  obtain ⟨y,k,u,l,n,e⟩ := exists_crossing (f.wit.critical.two_connected.2 _ f.mem) sub
    ⟨z,mem_inter.mpr ⟨zu,zt⟩⟩ vt (fun k => (mem_sdiff.mp (h.sub (mem_inter.mp k).1)).2 d)
  have yu := (mem_inter.mp k).1
  have adj := f.wit.edges e
  exact ⟨u,by_contra fun t => n (mem_inter.mpr
    ⟨h.closed y yu u (mem_sdiff.mpr ⟨f.rest l,t⟩) adj,mem_of_mem_erase l⟩),
    y,yu,adj.symm⟩

/-- Conversely, every component attached to D receives an actual edge
of every return from its spare. This needs no colouring of S. -/
theorem ReturnOn.reaches (h : Component G (S \ D) U)
    (touch : ∃ v ∈ D, ∃ y ∈ U, G.Adj v y) : ∃ y ∈ U, y ∈ T ∧ J.Adj i y := by
  obtain ⟨v,d,y,l,e⟩ := touch
  have yt := (f.rim m sel sink a d (mem_sdiff.mp (h.sub l)).1 e).1
  have low : D ⊆ lowPart J 4 T := fun z k =>
    let t := f.contains m sel sink a k
    mem_filter.mpr ⟨t,(f.full a k t).1⟩
  have c := LowShore.complement_connected f.wit.critical.crit low (f.connected m sel sink a)
  have sub : U ∩ T ⊆ T \ D := fun z k => mem_sdiff.mpr
    ⟨(mem_inter.mp k).2,(mem_sdiff.mp (h.sub (mem_inter.mp k).1)).2⟩
  have off : i ∉ S := fun t => (o.sibling i f.spare).away (mem_of_mem_erase (a.here t))
  obtain ⟨z,k,u,t,n,adj⟩ := exists_crossing c sub ⟨y,mem_inter.mpr ⟨l,yt⟩⟩
    (mem_sdiff.mpr ⟨f.mem,fun k => off (a.sub k)⟩)
    (fun k => off (mem_sdiff.mp (h.sub (mem_inter.mp k).1)).1)
  have inside := mem_inter.mp k
  have eq : u = i := by_contra fun q => n (mem_inter.mpr
    ⟨h.closed _ inside.1 _ (mem_sdiff.mpr
      ⟨f.rest (mem_erase.mpr ⟨q,(mem_sdiff.mp t).1⟩),(mem_sdiff.mp t).2⟩)
      (f.wit.edges adj),(mem_sdiff.mp t).1⟩)
  exact ⟨z,inside.1,inside.2,eq ▸ adj.symm⟩

theorem ReturnOn.private_hit (h : Component G (S \ D) U) (off : Disjoint U W)
    (touch : ∃ v ∈ D, ∃ y ∈ U, G.Adj v y) :
    ∃ y ∈ U, y ∈ T ∧ y ∈ fixed G s b \ W ∧ G.Adj i y := by
  obtain ⟨y,k,t,e⟩ := f.reaches m sel sink a h touch
  have old := mem_erase.mp (a.here (mem_sdiff.mp (h.sub k)).1)
  have n := disjoint_left.mp off k
  have d := ((o.sibling i f.spare).move_data m sel).1
  have edge := f.wit.edges e
  exact ⟨y,k,t,mem_sdiff.mpr ⟨mem_filter.mpr ⟨old.2,fun r =>
    n (d.all_contacts m old.2 ((d.meets m sel r old.1).mpr edge)).1⟩,n⟩,edge⟩

/-- Start with any one return to find such a component. -/
theorem ReturnOn.exterior :
    ∃ U, Component G (S \ D) U ∧ Disjoint U W ∧ ∃ v ∈ D, ∃ y ∈ U, G.Adj v y := by
  let A := T.erase i \ D
  have four : 4 ≤ degIn G A i := by
    apply (f.wit.critical.min_degree f.mem).trans
    apply card_le_card
    intro x t
    obtain ⟨xt,e⟩ := mem_anchors.mp t
    have edge := f.wit.edges e
    exact mem_anchors.mpr ⟨mem_sdiff.mpr
      ⟨mem_erase.mpr ⟨e.ne.symm,xt⟩,fun d => a.miss i f.spare x d edge⟩,edge⟩
  have sub : A ⊆ S \ D := sdiff_subset_sdiff f.rest Subset.rfl
  have here := a.here.trans (erase_subset ..)
  obtain ⟨z,l,fix,adj⟩ := ((o.sibling i f.spare).four_hits m sel sink le_rfl
    (sdiff_subset.trans (f.rest.trans a.here)) four).2
  obtain ⟨C,c,zc⟩ := component_exists G (sub l)
  refine ⟨C,c,?_,f.attachment m sel sink a c zc (mem_of_mem_erase (mem_sdiff.mp l).1)⟩
  by_contra no
  obtain ⟨v,t,y,k,_,ex⟩ := (o.sibling i f.spare).path_exit m sel sink le_rfl
    (c.sub.trans (sdiff_subset.trans here)) c.conn (not_disjoint_iff.mp no) ⟨z,zc,fix,adj⟩
  exact a.closed _ (c.sub t) _ (c.sub k) ex

#print axioms ReturnOn.reaches
end ThreeEdges.Support.Policy.Offer
