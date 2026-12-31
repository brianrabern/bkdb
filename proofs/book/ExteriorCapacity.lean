import ExteriorGrowth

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

variable (ext : o.StrongExterior D S U) (all : o.Returns S)

include m sel sink a f
theorem ReturnOn.high_sealed (h : Component G (S \ D) U) (k : u ∈ U) (hi : HighAt J T u) :
    u ∈ o.sealedIn S U {i} := by
  have cur := (o.ready.domain.along m sel (.single (o.choose_spare m sel f.spare))).cur
  have ru := release_high m cur f.wit hi
  have five := ((cur.1.1.1 b).1.opposite (m.degree_le _) ru.1 ru.2).1
  have eq : anchors J T u = anchors G (o.afterSwap i b) u :=
    eq_of_subset_of_card_le ((f.wit.anchors_le _).trans (filter_subset_filter _ f.wit.sub))
      (five.le.trans hi.2.ge)
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨k,f.unfixed m sel sink hi⟩,
    ⟨i,mem_singleton_self _,J,T,f,hi.1⟩,?_⟩
  intro v l e
  exact ⟨i,mem_singleton_self _,J,T,f,(mem_anchors.mp (eq.ge (mem_anchors.mpr
    ⟨a.side (mem_sdiff.mp (h.sub l)).1,e⟩))).1⟩

omit f
include ext all

/-- Every nonempty subfamily closes two releases per spare in each
exterior. The first return gives two highs. For each later return,
two distinct releases of the earlier union lose their last exit. -/
theorem StrongExterior.family (Q : Finset V) (sub : Q ⊆ o.pool) :
    2 * Q.card ≤ (o.sealedIn S U Q).card := by
  induction Q using Finset.induction_on with
  | empty => simp
  | @insert i Q fresh ih =>
    obtain ⟨hi,q⟩ := insert_subset_iff.mp sub
    obtain ⟨J,T,f⟩ := all _ hi
    obtain ⟨⟨z,k,t,y,e⟩,⟨v,l,h,w,p,r,n⟩,_⟩ := ext.2.2.2 i J T f
    rcases Q.eq_empty_or_nonempty with rfl|ne
    · have a1 := f.high_sealed m sel sink a ext.1 l h
      have a2 := f.high_sealed m sel sink a ext.1 p r
      change 1 < (o.sealedIn S U {i}).card
      exact one_lt_card.mpr ⟨w,a2,v,a1,n⟩
    have step := f.growth m sel sink a ext.1 ne all q fresh t k y e
    rw [card_insert_of_notMem fresh]
    have prev := ih q
    omega

theorem StrongExterior.capacity : 2 * o.pool.card ≤ (U \ fixed G s b).card :=
  (ext.family m sel sink a all _ Subset.rfl).trans (card_le_card (filter_subset ..))

omit ext in
theorem Erasure.capacity : ∃ U, o.StrongExterior D S U ∧
    2 * o.pool.card ≤ (U \ fixed G s b).card := by
  obtain ⟨U,x⟩ := a.common m sel sink all
  exact ⟨U,x,x.capacity m sel sink a all⟩

#print axioms StrongExterior.family
#print axioms Erasure.capacity
end ThreeEdges.Support.Policy.Offer
