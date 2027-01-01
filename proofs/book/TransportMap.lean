import WitnessUnion
import SinkMass

/-! # How the side changes under a sink projection -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.V3.Partition Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t : Sides V} {b : Bool} {K : Holds V}
    {C D A B Q R W T : Finset V} {v w x y z i : V}
    {J : SimpleGraph V} [DecidableRel J.Adj]

variable {p : V → V} {F : SimpleGraph V}
    (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) s) (path : ReflTransGen (P.Move G r K b) s t)
    (cur : (P.chosen G r).current K s) (now : (P.chosen G r).current K t)
    (q : Projection G s t b p)

/-- The projection points back to s. Take the inverse image to
carry a set from s to t. -/
def shadow (X : Finset V) (p : V → V) (W : Finset V) := X.filter fun v => p v ∈ W

omit [Fintype V] in
theorem mem_shadow : v ∈ shadow A p W ↔ v ∈ A ∧ p v ∈ W := mem_filter

omit [DecidableEq V] [Fintype V] in
theorem pairs_inj {X : Finset V} (inj : Set.InjOn p (↑X : Set V))
    (a : A ⊆ X) (c : C ⊆ X) :
    Set.InjOn (Prod.map p p) (↑(cutEdges G A C) : Set (V × V)) := by
  intro e h f k eq
  obtain ⟨u,v,_⟩ := mem_cutEdges.mp h
  obtain ⟨w,z,_⟩ := mem_cutEdges.mp k
  exact Prod.ext (inj (a u) (a w) (Prod.mk.inj eq).1) (inj (c v) (c z) (Prod.mk.inj eq).2)

include q
omit [Fintype V] in
theorem Projection.pin_fixed (k : v ∈ fixed G t b) : p v = v :=
  q.pins v (mem_filter.mp k).1 (mem_filter.mp (q.same.le k)).1

omit [Fintype V] in
theorem Projection.in_release (k : v ∈ releaseSetAt G t b) : p v ∈ releaseSetAt G s b := by
  obtain ⟨a,n⟩ := mem_sdiff.mp k
  exact mem_sdiff.mpr ⟨q.maps _ a,fun h => n ((q.fixed_iff _ a).mp h)⟩

omit [Fintype V] in
theorem Projection.in_shadow (h : v ∈ shadow (t b) p W \ fixed G t b) :
    p v ∈ W \ fixed G s b := by
  obtain ⟨k,n⟩ := mem_sdiff.mp h
  obtain ⟨u,l⟩ := mem_shadow.mp k
  exact mem_sdiff.mpr ⟨l,fun e => n ((q.fixed_iff _ u).mp e)⟩

include m sel sink path

theorem Projection.onto : (t b).image p = s b := by
  have num := (release_totals m sel sink path).1
  have size (u : Sides V) : (u b).card = (releaseSetAt G u b).card + (fixed G u b).card :=
    (card_sdiff_add_card_eq_card (show fixed G u b ⊆ u b from filter_subset ..)).symm
  apply eq_of_subset_of_card_le (image_subset_iff.mpr q.maps)
  rw [card_image_of_injOn q.inj,size t,size s,num,q.same]

theorem Projection.has_preimage (h : v ∈ s b) : ∃ u ∈ t b, p u = v :=
  mem_image.mp ((q.onto m sel sink path).ge h)

theorem Projection.shadow_release (sub : W ⊆ s b) :
    (shadow (t b) p W \ fixed G t b).image p = W \ fixed G s b := by
  refine Subset.antisymm (image_subset_iff.mpr fun _ => q.in_shadow) ?_
  intro v k
  obtain ⟨h,n⟩ := mem_sdiff.mp k
  obtain ⟨u,l,rfl⟩ := q.has_preimage m sel sink path (sub h)
  exact mem_image.mpr ⟨u,mem_sdiff.mpr ⟨mem_shadow.mpr ⟨l,h⟩,
    fun g => n ((q.fixed_iff _ l).mpr g)⟩,rfl⟩

/-- The projection reflects all edges between releases, as well as
edges at fixed vertices which occur in witnesses at both ends. -/
theorem Projection.reflect (u : x ∈ t b) (v : y ∈ t b)
    (a : x ∈ fixed G t b → Seen G (s b) x ∧ Seen G (t b) x)
    (c : y ∈ fixed G t b → Seen G (s b) y ∧ Seen G (t b) y)
    (e : G.Adj (p x) (p y)) : G.Adj x y := by
  have at_fixed {z w : V} (f : z ∈ fixed G t b) (k : w ∈ t b)
      (seen : Seen G (s b) z ∧ Seen G (t b) z) (edge : G.Adj (p z) (p w)) : G.Adj z w := by
    rw [q.pin_fixed f] at edge
    have inc : (anchors G (t b) z).image p ⊆ anchors G (s b) z := by
      intro i h
      obtain ⟨j,l,rfl⟩ := mem_image.mp h
      obtain ⟨jt,e⟩ := mem_anchors.mp l
      refine mem_anchors.mpr ⟨q.maps _ jt,?_⟩
      by_cases fix : j ∈ fixed G t b
      · rwa [q.pin_fixed fix]
      have g := q.edge _ (mem_filter.mp f).1 (fun _ => seen.1) j jt (fun h => (fix h).elim) e
      rwa [q.pin_fixed f] at g
    have eq := eq_of_subset_of_card_le inc (by
      rw [card_image_of_injOn (q.inj.mono (by exact_mod_cast (show anchors G (t b) z ⊆ t b from filter_subset ..)))]
      exact seen_top m sel (sink_again sink path) (sink _ path) f seen.2)
    obtain ⟨j,l,h⟩ := mem_image.mp (eq.ge (mem_anchors.mpr ⟨q.maps w k,edge⟩))
    exact q.inj (mem_anchors.mp l).1 k h ▸ (mem_anchors.mp l).2
  by_cases f : x ∈ fixed G t b
  · exact at_fixed f v (a f) e
  by_cases g : y ∈ fixed G t b
  · exact (at_fixed g u (c g) e.symm).symm
  let R := releaseSetAt G t b
  let S := releaseSetAt G s b
  have inc : (cutEdges G R R).image (Prod.map p p) ⊆ cutEdges G S S := by
    intro i h
    obtain ⟨j,l,rfl⟩ := mem_image.mp h
    obtain ⟨h,k,t⟩ := mem_cutEdges.mp l
    exact mem_cutEdges.mpr ⟨q.in_release h,q.in_release k,q.edge _ (mem_sdiff.mp h).1
      (fun f => ((mem_sdiff.mp h).2 f).elim) _ (mem_sdiff.mp k).1 (fun f => ((mem_sdiff.mp k).2 f).elim) t⟩
  have sub : R ⊆ t b := sdiff_subset
  have eq := eq_of_subset_of_card_le inc (by
    rw [card_image_of_injOn (pairs_inj q.inj sub sub),card_cutEdges,card_cutEdges]
    exact (release_totals m sel sink path).2.ge)
  have l : (p x,p y) ∈ cutEdges G S S := mem_cutEdges.mpr
    ⟨q.in_release (mem_sdiff.mpr ⟨u,f⟩),q.in_release (mem_sdiff.mpr ⟨v,g⟩),e⟩
  obtain ⟨i,k,h⟩ := mem_image.mp (eq.ge l)
  obtain ⟨j,w,z⟩ := mem_cutEdges.mp k
  rwa [← q.inj (sub j) u (Prod.mk.inj h).1,← q.inj (sub w) v (Prod.mk.inj h).2]

#print axioms Projection.reflect
end ThreeEdges.Support.Policy
