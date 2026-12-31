import ExteriorMinimum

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

/-- Take the union of the supports of all returns on the spares in Q. -/
def Covered (o : P.Offer G r K s b w W) (S Q : Finset V) (v : V) :=
  ∃ i ∈ Q, ∃ J T, o.ReturnOn S i J T ∧ v ∈ T

/-- A release already present with all its neighbours in U can
never again supply a crossing to a new part of the union. -/
noncomputable def sealedIn (o : P.Offer G r K s b w W) (S U Q : Finset V) :=
  (U \ fixed G s b).filter fun v =>
    o.Covered S Q v ∧ ∀ y ∈ U, G.Adj v y → o.Covered S Q y

variable {Q Q' : Finset V}

theorem Covered.mono (c : o.Covered S Q u) (sub : Q ⊆ Q') : o.Covered S Q' u := by
  obtain ⟨i,l,h⟩ := c
  exact ⟨i,sub l,h⟩

theorem sealed_mono (sub : Q ⊆ Q') : o.sealedIn S U Q ⊆ o.sealedIn S U Q' := by
  intro v k
  obtain ⟨t,c,e⟩ := mem_filter.mp k
  exact mem_filter.mpr ⟨t,c.mono sub,fun y l d => (e y l d).mono sub⟩

variable (g : o.ReturnOn S j L R) (h : Component G (S \ D) U)
include m sel sink a g h

theorem ReturnOn.growth (prev : Q.Nonempty) (all : o.Returns S) (sub : Q ⊆ o.pool)
    (fresh : j ∉ Q) (zr : z ∈ R) (zu : z ∈ U) (fix : z ∈ fixed G s b \ W) (jz : G.Adj j z) :
    (o.sealedIn S U Q).card + 2 ≤ (o.sealedIn S U (insert j Q)).card := by
  classical
  let B := (R.erase j ∩ U).filter fun y => ¬o.Covered S Q y
  let A := R.erase j \ B
  have bs : B ⊆ R.erase j := (filter_subset ..).trans inter_subset_left
  have non : B.Nonempty := by
    refine ⟨z,mem_filter.mpr ⟨mem_inter.mpr ⟨mem_erase.mpr ⟨jz.ne.symm,zr⟩,zu⟩,?_⟩⟩
    rintro ⟨i,l,J,T,f,k⟩
    exact fresh ((f.private_owner m sel sink g.spare k fix jz).symm ▸ l)
  obtain ⟨v,d⟩ := a.ne
  obtain ⟨i,l⟩ := prev
  obtain ⟨J,T,f⟩ := all _ (sub l)
  have left : A.Nonempty := ⟨v,mem_sdiff.mpr
    ⟨mem_erase.mpr ⟨fun e => (o.sibling j g.spare).away
      (e ▸ mem_of_mem_erase (a.here (a.sub d))),g.contains m sel sink a d⟩,
      fun k => (mem_filter.mp k).2 ⟨i,l,J,T,f,f.contains m sel sink a d⟩⟩⟩
  have cur := (o.ready.domain.along m sel (.single (o.choose_spare m sel g.spare))).cur
  have cut := g.wit.critical.erase_cut g.mem (capJ m cur g.wit _ g.mem)
    (sdiff_union_of_subset bs).symm (show Disjoint A B from disjoint_sdiff.symm) left non
  rw [← card_cutEdges] at cut
  have edge (e : V × V) (k : e ∈ cutEdges L A B) :
      e.1 ∈ o.sealedIn S U (insert j Q) \ o.sealedIn S U Q ∧
      ∀ y ∈ U, ¬o.Covered S Q y → G.Adj e.1 y → e.2 = y := by
    obtain ⟨b,r,adj⟩ := mem_cutEdges.mp k
    obtain ⟨p,n⟩ := mem_sdiff.mp b
    obtain ⟨q,off⟩ := mem_filter.mp r
    obtain ⟨x,y⟩ := mem_inter.mp q
    have d : e.1 ∉ D := fun t => off ⟨i,l,J,T,f,(f.rim m sel sink a t
      (g.rest x) (g.wit.edges adj)).1⟩
    have hit := h.closed _ y _ (mem_sdiff.mpr ⟨g.rest p,d⟩) (g.wit.edges adj).symm
    have inside : o.Covered S Q e.1 := by_contra fun t =>
      n (mem_filter.mpr ⟨mem_inter.mpr ⟨p,hit⟩,t⟩)
    obtain ⟨i',l',J',T',f',p'⟩ := inside
    have cover (v) (t : v ∈ T') : o.Covered S Q v := ⟨i',l',J',T',f',t⟩
    obtain ⟨out,uniq⟩ := f'.outlet m sel sink a g h p' p (mem_of_mem_erase x) y
      (fun t => off (cover _ t)) adj
    have only (w) (t : w ∈ U) (no : ¬o.Covered S Q w) (e' : G.Adj e.1 w) :=
      uniq w t (fun k => no (cover w k)) e'
    refine ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨hit,out.2.2.1⟩,
      (cover _ p').mono (subset_insert ..),?_⟩,
      fun k => off ((mem_filter.mp k).2.2 _ y (g.wit.edges adj))⟩,only⟩
    intro w t e'
    by_cases c : o.Covered S Q w
    · exact c.mono (subset_insert ..)
    exact ⟨j,mem_insert_self ..,L,R,g,(only w t c e') ▸ mem_of_mem_erase x⟩
  have le : 2 ≤ (o.sealedIn S U (insert j Q) \ o.sealedIn S U Q).card := by
    apply cut.trans
    apply card_le_card_of_injOn Prod.fst (fun e k => (edge e k).1)
    intro e k t l eq
    obtain ⟨_,b,adj⟩ := mem_cutEdges.mp l
    obtain ⟨q,n⟩ := mem_filter.mp b
    exact Prod.ext eq ((edge e k).2 _ (mem_inter.mp q).2 n
      (by rw [show e.1 = t.1 from eq]; exact g.wit.edges adj))
  rw [card_sdiff_of_subset (sealed_mono (subset_insert ..))] at le
  omega

#print axioms ReturnOn.growth
end ThreeEdges.Support.Policy.Offer
