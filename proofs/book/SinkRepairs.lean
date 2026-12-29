import TwoRepairs
import HoleArrangement

/-! # The abstract repair principle instantiated on a sink -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition Relation
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t u : Sides V} {b : Bool}
    {K : Holds V} {D C A B : Finset V} {p : V → V} {z : V}

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) s)
include m sel sink

/-- The states are actual reachable positions. An obligation is violated
when its core misses all holes. Both repairs are single moves. -/
theorem sink_repairs (L : Finset (Finset V))
    (cat : ∀ D ∈ L, P.InCatalogue G r K s b D)
    (supply : ∀ D ∈ L, ∀ t, ReflTransGen (P.Move G r K b) s t → CoreAt G t b D →
      ∃ q W, Nonempty (P.Offer G r K t b q W) ∧ W ∩ fixed G t b = D) :
    TwoRepairs L (PrivateTriple G (fixed G s b))
      (fun (t : {t // ReflTransGen (P.Move G r K b) s t}) D =>
        Disjoint D (P.holes G r K t.val b)) := by
  classical
  rintro ⟨t,p⟩ D hd clear
  have live := (catalogue_iff m sel sink p (cat _ hd)).mpr clear
  obtain ⟨q,W,⟨o⟩,supp⟩ := supply _ hd t p live
  have size := o.ready.size
  have many := o.size
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp (show 1 < o.pool.card by omega)
  have home := sink_again sink p
  obtain ⟨u,hu,_,_,_,both⟩ := o.common_losses m sel home
  have pi := p.tail (o.choose_spare m sel hi)
  have pj := p.tail (o.choose_spare m sel hj)
  refine ⟨⟨_,pi⟩,⟨_,pj⟩,not_disjoint_iff.mpr ⟨u,supp.le hu,(both i hi).1⟩,
    not_disjoint_iff.mpr ⟨u,supp.le hu,(both j hj).1⟩,?_⟩
  intro A ha B hb oldA newA oldB newB
  rw [← fixed_eq m sel sink p]
  exact o.triple m sel home supp live hi hj ne
    oldA ((catalogue_iff m sel sink pi (cat _ ha)).mpr newA)
    oldB ((catalogue_iff m sel sink pj (cat _ hb)).mpr newB)

#print axioms sink_repairs
end ThreeEdges.Support.Policy
