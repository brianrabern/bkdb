import MarkRows

/-! # The full local census whenever a high has two high neighbours -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {x y w z : V} {R Q D E : Finset V}
open BK9.V3
variable {J : SimpleGraph V} [DecidableRel J.Adj] {W X Y C T : Finset V}
    {K : Holds V} {u v : V}

variable {A B L U : Finset V} {a c : V} {F : SimpleGraph V} [DecidableRel F.Adj]

theorem direct_census (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (cur : (P.chosen G r).current K s) (j : Witness G (s b) J W)
    (balance : potential J W ≤ 2)
    (fork : Fork J W) : Nonempty (P.LocalShape G s b J W) := by
  classical
  let X := W
  let L := lowsOf J X
  let H := tops J X
  let _ : Nonempty V := ⟨fork.choose⟩
  obtain ⟨A,I,Z,tri,d,a,live⟩ := mark_rows m sel cur j
  let C : Census V := ⟨X,L,A,I,fun _ => ∅,Z.biUnion tri⟩
  have ls : L ⊆ X := filter_subset _ _
  have split : ∀ x ∈ H, degIn J L x + degIn J H x = 5 := by
    intro x hx
    rw [← degIn_union (show Disjoint L H from disjoint_sdiff)]
    change degIn J (L ∪ (X \ L)) x = 5
    rw [union_sdiff_of_subset ls]
    exact (top_high m cur j hx).2
  refine ⟨⟨C,rfl,rfl,live,?_,biUnion_subset.mpr (fun z hz => (a.data z hz).2.1)⟩⟩
  intro pick choices
  let D : Census V := {C with pick := pick}
  have mark : D.designated = Z := d.designated
  have count : D.pairs = Z.card := congrArg Finset.card mark
  obtain ⟨R,sub,sz,partners⟩ := d.partners split
  refine ⟨j.critical,balance,ls,fun _ h => (mem_filter.mp h).2,
    fun _ h => (top_high m cur j h).2,?_,d.large fork,⟨R,sub,sz.trans count.symm,partners⟩,
    d.distinct,?_,d.active,fun x hx => (choices x hx).1,?_,?_,?_,?_,
    d.base,fun _ hx _ hy => d.stable hx hy⟩
  · change H.card = A.card + D.pairs + I.card
    rw [count]
    exact d.size
  · exact fun x hx => (choices x hx).2.2
  · exact biUnion_subset.mpr (fun x hx => (choices x hx).2.1)
  · exact biUnion_subset.mpr (fun z hz => (a.data z hz).1)
  · intro v hv
    obtain ⟨z,hz,vt⟩ := mem_biUnion.mp hv
    obtain ⟨low,_,⟨cl,three⟩,_⟩ := a.data z hz
    have inc : (tri z).erase v ⊆ anchors J L v := by
      intro u hu
      obtain ⟨ne,k⟩ := mem_erase.mp hu
      exact mem_anchors.mpr ⟨low k,cl vt k ne.symm⟩
    have le := card_le_card inc
    rw [card_erase_of_mem vt,three] at le
    exact le
  · intro z hz
    have zz := mark.le hz
    obtain ⟨_,_,⟨_,three⟩,edges⟩ := a.data z zz
    rw [← three]
    apply card_le_card
    exact fun v hv => mem_anchors.mpr ⟨mem_biUnion.mpr ⟨z,zz,hv⟩,edges _ hv⟩

#print axioms direct_census
end ThreeEdges.Support.Policy
