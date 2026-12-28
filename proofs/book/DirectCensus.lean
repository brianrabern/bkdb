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

open Marking

theorem direct_census (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (cur : (P.chosen G r).current K s) (j : Witness G (s b) J W)
    (non : ¬ FiveOreOn J W)
    (fork : Fork J W) : Nonempty (P.LocalShape G s b J W) := by
  classical
  let X := W
  let L := lowsOf J X
  let H := tops J X
  let _ : Nonempty V := ⟨fork.choose⟩
  obtain ⟨A,I,Z,tri,d,a,live⟩ := mark_rows m sel cur j
  let C : Census V := ⟨X,L,A,I,fun _ => ∅,layer Z tri 1,layer Z tri 2⟩
  have ls : L ⊆ X := filter_subset _ _
  have split : ∀ x ∈ H, degIn J L x + degIn J H x = 5 := by
    intro x hx
    rw [← degIn_union (show Disjoint L H from disjoint_sdiff)]
    change degIn J (L ∪ (X \ L)) x = 5
    rw [union_sdiff_of_subset ls]
    exact (top_high m cur j hx).2
  have payload (n) : (layer Z tri n).biUnion id ⊆ W ∩ fixed G s b := by
    intro v hv
    obtain ⟨T,ht,k⟩ := mem_biUnion.mp hv
    obtain ⟨z,hz,rfl⟩ := mem_image.mp (mem_filter.mp ht).1
    exact (a.data _ hz).2.1 k
  have sep (n) : (↑(layer Z tri n) : Set (Finset V)).PairwiseDisjoint id :=
    fun _ h _ k => a.separate (mem_filter.mp h).1 (mem_filter.mp k).1
  have paid (n) (v) (hv : v ∈ (layer Z tri n).biUnion id) : n ≤ degIn J Z v := by
    obtain ⟨T,ht,k⟩ := mem_biUnion.mp hv
    exact (mem_filter.mp ht).2.ge.trans (a.contacts (T := T) k)
  refine ⟨⟨C,rfl,rfl,live,?_,union_subset (payload 1) (payload 2)⟩⟩
  · intro pick choices
    let D : Census V := {C with pick := pick}
    have count : D.pairs = Z.card := a.count
    have mark : D.designated = Z := d.designated
    obtain ⟨R,sub,sz,partners⟩ := d.partners split
    refine ⟨j.critical,non,ls,fun _ h => (mem_filter.mp h).2,
      fun _ h => (top_high m cur j h).2,?_,d.large fork,⟨R,sub,sz.trans count.symm,partners⟩,
      d.distinct,?_,d.active,fun x hx => (choices x hx).1,?_,?_,sep 1,sep 2,a.across,
      ?_,?_,d.base,fun _ hx _ hy => d.stable hx hy,fun sz _ hx => d.triple split sz hx⟩
    · change H.card = A.card + D.pairs + I.card
      rw [count]
      exact d.size
    · exact fun x hx => (choices x hx).2.2
    · exact biUnion_subset.mpr (fun x hx => (choices x hx).2.1)
    · intro T ht
      have here : T ∈ Z.image tri := a.layers ▸ (show T ∈ layer Z tri 1 ∪ layer Z tri 2 from ht)
      obtain ⟨z,hz,rfl⟩ := mem_image.mp here
      obtain ⟨sub,_,⟨cl,three⟩,_⟩ := a.data z hz
      exact ⟨sub,three,cl⟩
    · intro v hv
      change 1 ≤ degIn J D.designated v
      rw [mark]
      exact paid 1 v hv
    · intro v hv
      change 2 ≤ degIn J D.designated v
      rw [mark]
      exact paid 2 v hv

#print axioms direct_census
end ThreeEdges.Support.Policy
