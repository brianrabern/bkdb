import PrivateTriple

/-! # Meeting a whole family of obstructions -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition Relation
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t u : Sides V} {b : Bool}
    {K : Holds V} {D C A B : Finset V} {p : V → V} {z : V}

/-- Only positions where D is live and all other requirements
are already met need an offer. -/
def CanExtend (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : Sides V) (K : Holds V) (s : Sides V) (b : Bool)
    (L : Finset (Finset V)) (D : Finset V) : Prop :=
  ∀ t, ReflTransGen (P.Move G r K b) s t → CoreAt G t b D →
    (∀ A ∈ L, A ≠ D → ¬ Disjoint A (P.holes G r K t b)) →
      ∃ q W, Nonempty (P.Offer G r K t b q W) ∧ W ∩ fixed G t b = D

/-- Demand an offer and exclude a private triple centred here. -/
def Removable (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : Sides V) (K : Holds V) (s : Sides V) (b : Bool)
    (L : Finset (Finset V)) (D : Finset V) : Prop :=
  P.CanExtend G r K s b L D ∧
    ∀ A ∈ L.erase D, ∀ B ∈ L.erase D, ¬ PrivateTriple G (fixed G s b) D A B

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) s)
include m sel sink

/-- Build the transversal backwards in a removal ordering. -/
theorem arrange_holes (L : Finset (Finset V))
    (cat : ∀ D ∈ L, P.InCatalogue G r K s b D)
    (order : ∀ U ⊆ L, U.Nonempty → ∃ D ∈ U, P.Removable G r K s b U D) :
    ∃ t, ReflTransGen (P.Move G r K b) s t ∧
      ∀ D ∈ L, ¬ Disjoint D (P.holes G r K t b) := by
  classical
  induction L using Finset.strongInductionOn with
  | _ L ih =>
    by_cases pos : L.Nonempty
    · obtain ⟨D,hd,supply,free⟩ := order L Subset.rfl pos
      have sub := erase_subset D L
      obtain ⟨t,p,hit⟩ := ih _ (erase_ssubset hd) (fun _ k => cat _ (sub k))
        (fun _ k => order _ (k.trans sub))
      by_cases clear : Disjoint D (P.holes G r K t b)
      · have live := (catalogue_iff m sel sink p (cat D hd)).mpr clear
        obtain ⟨q,W,⟨o⟩,supp⟩ := supply t p live
          (fun _ k ne => hit _ (mem_erase.mpr ⟨ne,k⟩))
        have later (A) (ha : A ∈ L.erase D) : P.InCatalogue G r K t b A := by
          obtain ⟨u,a,c⟩ := cat _ (sub ha)
          exact ⟨u,(sink _ p).trans a,c⟩
        rw [← fixed_eq m sel sink p] at free
        obtain ⟨i,hi,new⟩ := o.augment m sel (sink_again sink p) supp live later hit free
        rw [insert_erase hd] at new
        exact ⟨_,p.tail (o.choose_spare m sel hi),new⟩
      refine ⟨t,p,fun A k => ?_⟩
      by_cases eq : A = D
      · exact eq.symm ▸ clear
      exact hit _ (mem_erase.mpr ⟨eq,k⟩)
    exact ⟨s,.refl,fun D h => (pos ⟨D,h⟩).elim⟩

/-- The simultaneous criterion specialized to all cores of the sink. -/
theorem colour_by_removal
    (order : ∀ U : Finset (Finset V), (∀ D ∈ U, P.InCatalogue G r K s b D) →
      U.Nonempty → ∃ D ∈ U, P.Removable G r K s b U D) :
    ∃ t, ReflTransGen (P.Move G r K b) s t ∧ ColOn G (t b) 4 := by
  classical
  let L := univ.filter (P.InCatalogue G r K s b)
  have cat : ∀ D ∈ L, P.InCatalogue G r K s b D := fun _ k => (mem_filter.mp k).2
  obtain ⟨t,path,hit⟩ := arrange_holes m sel sink L cat (fun U sub =>
    order U (fun D h => cat _ (sub h)))
  exact ⟨t,path,(sink_transversal m sel sink path).mpr
    (fun D h => hit D (mem_filter.mpr ⟨mem_univ _,h⟩))⟩

/-- A forest in the usual deletion formulation. Adjacency is sharing
an actual fixed vertex. Each nonempty induced subgraph has a leaf
or an isolated vertex. -/
def OverlapForest (L : Finset (Finset V)) : Prop :=
  ∀ U ⊆ L, U.Nonempty → ∃ D ∈ U,
    ∀ A ∈ U, A ≠ D → ¬ Disjoint D A →
    ∀ B ∈ U, B ≠ D → ¬ Disjoint D B → A = B

/-- On a forest the choices can always be made simultaneously,
given the local supply at isolated live obstructions. -/
theorem forest_transversal (L : Finset (Finset V))
    (cat : ∀ D ∈ L, P.InCatalogue G r K s b D)
    (supply : ∀ U ⊆ L, ∀ D ∈ U, P.CanExtend G r K s b U D)
    (forest : OverlapForest L) :
    ∃ t, ReflTransGen (P.Move G r K b) s t ∧
      ∀ D ∈ L, ¬ Disjoint D (P.holes G r K t b) := by
  apply arrange_holes m sel sink L cat
  intro U sub ne
  obtain ⟨D,hd,leaf⟩ := forest U sub ne
  refine ⟨D,hd,supply U sub D hd,?_⟩
  intro A ha B hb triple
  obtain ⟨da,db,ab,_⟩ := triple
  exact ab (leaf A (mem_erase.mp ha).2 (mem_erase.mp ha).1 da
    B (mem_erase.mp hb).2 (mem_erase.mp hb).1 db)

#print axioms forest_transversal
#print axioms arrange_holes
#print axioms colour_by_removal
end ThreeEdges.Support.Policy
