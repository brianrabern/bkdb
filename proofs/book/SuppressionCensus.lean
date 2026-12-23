import MarkRows

/-! # The full local census whenever a reduced high has two high neighbours -/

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

theorem suppression_census (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (cur : (P.chosen G r).current K s) (j : Witness G (s b) J W)
    (non : ¬ FiveOreOn J W) (f : Strip J W (interiors J W) F)
    (fork : Fork F (coreSet J W)) : Nonempty (P.LocalShape G s b J W) := by
  classical
  let X := coreSet J W
  let L := lowsOf F X
  let H := tops F X
  let _ : Nonempty V := ⟨fork.choose⟩
  obtain ⟨A,I,Z,tri,d,a,live⟩ := mark_rows m sel cur j f
  let C : Census V := ⟨X,L,A,I,fun _ => ∅,layer Z tri 1,layer Z tri 2⟩
  let E := L.filter fun v => degIn J W v = 5
  have ls : L ⊆ X := filter_subset _ _
  have split : ∀ x ∈ H, degIn F L x + degIn F H x = 5 := by
    intro x hx
    rw [← degIn_union (show Disjoint L H from disjoint_sdiff)]
    change degIn F (L ∪ (X \ L)) x = 5
    rw [union_sdiff_of_subset ls]
    exact (f.top_iff.mp hx).2
  have payload (n) : (layer Z tri n).biUnion id ⊆ W ∩ fixed G s b := by
    intro v hv
    obtain ⟨T,ht,k⟩ := mem_biUnion.mp hv
    obtain ⟨z,hz,rfl⟩ := mem_image.mp (mem_filter.mp ht).1
    exact (a.data _ hz).2.1 k
  have sep (n) : (↑(layer Z tri n) : Set (Finset V)).PairwiseDisjoint id :=
    fun _ h _ k => a.separate (mem_filter.mp h).1 (mem_filter.mp k).1
  have paid (n) (v) (hv : v ∈ (layer Z tri n).biUnion id) : n ≤ degIn F Z v := by
    obtain ⟨T,ht,k⟩ := mem_biUnion.mp hv
    exact (mem_filter.mp ht).2.ge.trans (a.contacts (T := T) k)
  have original : ∀ z ∈ fixed G s b, ∀ w ∈ fixed G s b, F.Adj z w → G.Adj z w := by
    intro z hz w _ e
    rcases f.added _ _ e with old | hi
    · exact j.edges old
    exact False.elim ((mem_filter.mp hz).2 (release_high m cur j hi))
  refine ⟨⟨C,F,inferInstance,live,?_,union_subset (payload 1) (payload 2),original,E,filter_subset _ _,?_,?_⟩⟩
  · intro pick choices
    let D : Census V := {C with pick := pick}
    have count : D.pairs = Z.card := a.count
    have mark : D.designated = Z := d.designated
    obtain ⟨R,sub,sz,partners⟩ := d.partners split
    refine ⟨f.critical,mt f.liftOre non,ls,fun _ h => (mem_filter.mp h).2,
      fun _ h => (f.top_iff.mp h).2,?_,d.large fork,⟨R,sub,sz.trans count.symm,partners⟩,
      d.distinct,?_,d.active,fun x hx => (choices x hx).1,?_,?_,sep 1,sep 2,a.across,
      ?_,?_,d.base,fun _ hx _ hy => d.stable hx hy,fun sz _ hx => d.triple split sz hx⟩
    · change H.card = A.card + D.pairs + I.card
      rw [count]
      exact d.size
    · intro x hx v hv
      obtain ⟨_,vw,e,lo,out⟩ := (choices x hx).2 _ hv
      exact (f.top_edge (d.active hx) (ls (f.low_neighbour vw lo out).1)).mpr e
    · intro v hv
      obtain ⟨x,hx,k⟩ := mem_biUnion.mp hv
      obtain ⟨_,vw,_,lo,out⟩ := (choices x hx).2 _ k
      exact (f.low_neighbour vw lo out).1
    · intro T ht
      have here : T ∈ Z.image tri := a.layers ▸ (show T ∈ layer Z tri 1 ∪ layer Z tri 2 from ht)
      obtain ⟨z,hz,rfl⟩ := mem_image.mp here
      obtain ⟨sub,_,⟨cl,three⟩,_⟩ := a.data z hz
      exact ⟨sub,three,cl⟩
    · intro v hv
      change 1 ≤ degIn F D.designated v
      rw [mark]
      exact paid 1 v hv
    · intro v hv
      change 2 ≤ degIn F D.designated v
      rw [mark]
      exact paid 2 v hv
  · intro x hx
    obtain ⟨xl,hi⟩ := mem_filter.mp hx
    exact ⟨(mem_sdiff.mp (ls xl)).1,hi.ge⟩
  intro empty
  have none : interiors J W = ∅ := by
    by_contra ne
    obtain ⟨v,vl,hi⟩ := f.lost_high (capJ m cur j) ne
    exact (ne_empty_of_mem (show v ∈ E from mem_filter.mpr ⟨vl,hi⟩)) empty
  exact ⟨show W \ interiors J W = W by simp [none],f.restore none⟩

#print axioms suppression_census
end ThreeEdges.Support.Policy
