import TransportTriple

/-! # A single reference position suffices for all the repairs -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.V3.Partition Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t : Sides V} {b : Bool} {K : Holds V}
    {C D A B Q R W T : Finset V} {v w x y z i : V}
    {J : SimpleGraph V} [DecidableRel J.Adj]

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) s)
include m sel sink

/-- Keep the cores blocked at the reference position blocked, and
block as many more as possible. Every offer on a remaining core
must have two rivals, both now blocked. -/
theorem extremal_rivals :
    ∃ t, ReflTransGen (P.Move G r K b) s t ∧
      (∀ D, CoreAt G t b D → CoreAt G s b D) ∧
      ∀ D, CoreAt G t b D → ∀ i W, Nonempty (P.Offer G r K t b i W) →
        W ∩ fixed G t b = D →
        ∃ A B, P.InCatalogue G r K s b A ∧ P.InCatalogue G r K s b B ∧
          ¬ CoreAt G t b A ∧ ¬ CoreAt G t b B ∧ PrivateTriple G (fixed G s b) D A B := by
  classical
  let L := univ.filter (P.InCatalogue G r K s b)
  let hit (u : Sides V) := L.filter fun A => ¬ Disjoint A (P.holes G r K u b)
  let M := univ.filter fun t => ReflTransGen (P.Move G r K b) s t ∧ hit s ⊆ hit t
  obtain ⟨t,k,top⟩ := exists_max_image M (fun t => (hit t).card)
    ⟨s,mem_filter.mpr ⟨mem_univ _,.refl,Subset.rfl⟩⟩
  obtain ⟨path,keep⟩ := (mem_filter.mp k).2
  have cat (A) (j : A ∈ hit t) : P.InCatalogue G r K s b A :=
    (mem_filter.mp (mem_filter.mp j).1).2
  have later (A) (j : A ∈ hit t) : P.InCatalogue G r K t b A := by
    obtain ⟨u,p,h⟩ := cat A j
    exact ⟨u,(sink _ path).trans p,h⟩
  have off (A) (h : A ∈ hit t) (d : CoreAt G t b A) : False :=
    (mem_filter.mp h).2 (d.clear m sel (sink_again sink path))
  refine ⟨t,path,?_,?_⟩
  · intro D d
    have dc : P.InCatalogue G r K s b D := ⟨t,path,d⟩
    apply (catalogue_iff m sel sink .refl dc).mpr
    by_contra no
    exact off _ (keep (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,dc⟩,no⟩)) d
  rintro D d i W ⟨o⟩ eq
  by_contra no
  have free : ∀ A ∈ hit t, ∀ B ∈ hit t, ¬ PrivateTriple G (fixed G t b) D A B := by
    rw [fixed_eq m sel sink path]
    exact fun A a B z tr => no ⟨A,B,cat _ a,cat _ z,off _ a,off _ z,tr⟩
  obtain ⟨j,l,new⟩ := o.augment m sel (sink_again sink path) eq d later
    (fun _ a => (mem_filter.mp a).2) free
  have inc : insert D (hit t) ⊆ hit (o.afterSwap j) := by
    intro A a
    refine mem_filter.mpr ⟨?_,new A a⟩
    rcases mem_insert.mp a with rfl|q
    · exact mem_filter.mpr ⟨mem_univ _,t,path,d⟩
    exact (mem_filter.mp q).1
  have le := top _ (mem_filter.mpr ⟨mem_univ _,path.tail (o.choose_spare m sel l),
    keep.trans ((subset_insert ..).trans inc)⟩)
  have more := card_le_card inc
  rw [card_insert_of_notMem (show D ∉ hit t from fun h => off D h d)] at more
  omega

variable (cur : (P.chosen G r).current K s)
include cur

/-- The bound is tested at s alone. The supply need only produce
one offer at a time, and only when there are no new live cores. -/
theorem colour_by_five
    (bound : ∀ D, P.InCatalogue G r K s b D → ∀ n, P.Recorded G r K s b D n →
        n + 2 * (D ∩ P.holes G r K s b).card ≤ 5)
    (supply : ∀ t, ReflTransGen (P.Move G r K b) s t →
      (∀ D, CoreAt G t b D → CoreAt G s b D) →
      ¬ ColOn G (t b) 4 → ∃ D, CoreAt G t b D ∧
        ∃ i W, Nonempty (P.Offer G r K t b i W) ∧ W ∩ fixed G t b = D) :
    ∃ t, ReflTransGen (P.Move G r K b) s t ∧ ColOn G (t b) 4 := by
  obtain ⟨t,path,only,rivals⟩ := extremal_rivals m sel sink
  refine ⟨t,path,?_⟩
  by_contra no
  obtain ⟨D,d,i,W,o,eq⟩ := supply t path only no
  obtain ⟨A,B,a,c,_,_,tr⟩ := rivals D d i W o eq
  have dc : P.InCatalogue G r K s b D := ⟨t,path,d⟩
  obtain ⟨n,u⟩ := dc.recorded cur
  obtain ⟨k,v⟩ := a.recorded cur
  obtain ⟨l,w⟩ := c.recorded cur
  have big := (u.triple m sel sink cur v w tr).2.2
  have empty := disjoint_iff_inter_eq_empty.mp ((only _ d).clear m sel sink)
  dsimp only at big
  rw [empty,card_empty] at big
  have := bound D dc n u
  have := bound A a k v
  have := bound B c l w
  omega

#print axioms extremal_rivals
#print axioms colour_by_five
end ThreeEdges.Support.Policy
