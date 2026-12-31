import ExteriorTwo
import ImmediateReturn

/-! # Common exterior at a minimum, with no maximum partial colouring -/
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

def Returns (o : P.Offer G r K s b w W) (S : Finset V) :=
  ∀ i ∈ o.pool, ∃ J T, o.ReturnOn S i J T

def StrongExterior (o : P.Offer G r K s b w W) (D S U : Finset V) :=
  Component G (S \ D) U ∧ Disjoint U W ∧
  (∃ v ∈ D, ∃ y ∈ U, G.Adj v y) ∧
  ∀ (i : V) (J : SimpleGraph V) [DecidableRel J.Adj] (T : Finset V), o.ReturnOn S i J T →
    (∃ z ∈ U, z ∈ T ∧ z ∈ fixed G s b \ W ∧ G.Adj i z) ∧
    (∃ v ∈ U, HighAt J T v ∧ ∃ y ∈ U, HighAt J T y ∧ y ≠ v) ∧
    4 ≤ ((U \ fixed G s b) ∩ T).card ∧
    ∀ (j : V) (L : SimpleGraph V) (R : Finset V), o.ReturnOn S j L R → i ≠ j →
      2 ≤ ((U ∩ R).filter (Outlet G s b U T J)).card

include m sel sink a
theorem Erasure.every (all : o.Returns S)
    (h : Component G (S \ D) U) (off : Disjoint U W)
    (touch : ∃ v ∈ D, ∃ y ∈ U, G.Adj v y) : o.StrongExterior D S U := by
  classical
  refine ⟨h,off,touch,?_⟩
  intro i J dec T f
  have big := o.size
  have num := o.ready.size
  obtain ⟨j,l,n⟩ := exists_mem_ne (show 1 < o.pool.card by omega) i
  obtain ⟨L,R,g⟩ := all _ l
  refine ⟨f.private_hit m sel sink a h off touch,
    f.two_highs m sel sink a g h off touch n.symm,
    f.four m sel sink a g h off touch n.symm,?_⟩
  intro j L R g d
  obtain ⟨z,k,t,y,e⟩ := g.private_hit m sel sink a h off touch
  exact f.two_outlets m sel sink a g h d.symm t k y e

theorem Erasure.common (all : o.Returns S) : ∃ U, o.StrongExterior D S U := by
  classical
  obtain ⟨J,T,f⟩ := all _ o.spare
  obtain ⟨U,h,off,touch⟩ := f.exterior m sel sink a
  exact ⟨U,a.every m sel sink all h off touch⟩

omit a
variable (o' : P.Offer G r K s b w W)

/-- At a local minimum of the number of minimal uncolourable supports
we can work on the whole side minus the departing high. -/
theorem minimum_exterior (least : P.LeastSupports G r K s b) (bad : MinimalBad G W) :
    let X := (s b).erase o'.high
    o'.Returns X ∧ ∀ D, o'.Erasure X D → ∃ U, o'.StrongExterior D X U := by
  intro X
  have all : o'.Returns X := by
    intro i k
    obtain ⟨J,_,T,f,_,t,_⟩ := (o'.sibling i k).immediate m sel least bad
    refine ⟨J,T,k,f,?_,t⟩
    simpa [X,exchange,sibling] using f.sub
  exact ⟨all,fun D a => a.common m sel sink all⟩

omit sink in
theorem blank_exterior (p : P.BestPaint G r K s b Y) (blank : o'.high ∈ s b \ Y) :
    o'.Returns Y ∧ ∀ D, o'.Erasure Y D → ∃ U, o'.StrongExterior D Y U := by
  have all : o'.Returns Y := by
    intro i k
    have n : i ≠ o'.high := fun e => (o'.sibling i k).away (e.symm ▸ o'.ready.here o'.hrow)
    obtain ⟨_,sub,out,_,bad⟩ := o'.option_data m sel p blank (mem_insert_of_mem k)
    rw [atOption,ite_eq_right n] at sub
    obtain ⟨T,t,J,h,c,_⟩ := exists_criticalOn bad
    refine ⟨J,T,k,⟨t.trans sub,h,c⟩,t,?_⟩
    by_contra no
    exact c.bad (colOn_of_subgraph p.paint
      (fun v l => (mem_insert.mp (t l)).resolve_left fun e => no (e ▸ l))
      (fun _ _ _ _ e => h e))
  exact ⟨all,fun D a => a.common m sel p.sink all⟩

#print axioms minimum_exterior
#print axioms blank_exterior
end ThreeEdges.Support.Policy.Offer
