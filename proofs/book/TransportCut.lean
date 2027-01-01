import TransportMass

/-! # Any two positions can be compared on the same side -/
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

variable (base : Base G (s b) (· ∈ W)) (sub : W ⊆ s b)

/-- At a fixed vertex keep all release neighbours and all present
neighbours which occurred with it in some witness of the sink. -/
structure Guard (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : Sides V) (K : Holds V) (t : Sides V) (b : Bool) (B : Finset V) : Prop where
  sub : B ⊆ t b
  stay : ∀ v ∈ B, v ∈ fixed G t b → ∀ z ∈ t b, G.Adj v z →
    (z ∉ fixed G t b ∨ ∃ u, ReflTransGen (P.Move G r K b) t u ∧
      (P.chosen G r).current K u ∧ ∃ J Y, Witness G (u b) J Y ∧ v ∈ Y ∧ z ∈ Y) → z ∈ B

theorem Guard.union (a : P.Guard G r K t b A) (c : P.Guard G r K t b C) :
    P.Guard G r K t b (A ∪ C) := by
  refine ⟨union_subset a.sub c.sub,?_⟩
  intro v k f z l g h
  rcases mem_union.mp k with u|u
  · exact mem_union_left _ (a.stay _ u f _ l g h)
  exact mem_union_right _ (c.stay _ u f _ l g h)

include m sel sink path cur q base

theorem Projection.guards : P.Guard G r K t b (shadow (t b) p W) := by
  refine ⟨filter_subset ..,?_⟩
  intro v k f z l g h
  have w := (mem_shadow.mp k).2
  rw [q.pin_fixed f] at w
  obtain ⟨I,Y,j,a,inc⟩ := base v w
  refine mem_shadow.mpr ⟨l,inc _ ?_⟩
  by_cases fix : z ∈ fixed G t b
  · obtain ⟨u,d,c,F,Z,i,vz,zz⟩ := h.resolve_left (not_not.mpr fix)
    rw [q.pin_fixed fix]
    exact fixed_keeps m sel c cur (sink _ (path.trans d)) i j vz a (q.same.le f)
      (mem_filter.mp (q.same.le fix)).1 (.inl zz) g
  have e := q.edge _ (mem_filter.mp f).1 (fun _ => ⟨I,Y,j,a⟩) z l (fun h => (fix h).elim) g
  rw [q.pin_fixed f] at e
  have no := (mem_sdiff.mp (q.in_release (mem_sdiff.mpr ⟨l,fix⟩))).2
  exact release_closed m cur j a (q.same.le f)
    (by_contra fun t => no (mem_filter.mpr ⟨q.maps _ l,t⟩)) e

include sub

/-- Count each lost incidence once, from its release end. -/
theorem Projection.missing_card :
    (innerEdges G s b W \
      (innerEdges G t b (shadow (t b) p W)).image (Prod.map p p)).card =
    (W ∩ P.holes G r K t b).card := by
  have st : shadow (t b) p W ⊆ t b := filter_subset ..
  have inj : Set.InjOn (Prod.map p p) (↑(innerEdges G t b (shadow (t b) p W)) : Set (V × V)) :=
    pairs_inj q.inj (sdiff_subset.trans st) st
  rw [card_sdiff_of_subset (q.inner_sub base),card_image_of_injOn inj]
  have := q.inner_mass m sel sink path cur base sub
  omega

omit m sel sink path cur base sub [Fintype V] in
private theorem Projection.lost {u : V} (xw : x ∈ shadow (t b) p W)
    (uw : u ∈ shadow (t b) p W) (free : x ∉ fixed G t b)
    (adj : G.Adj (p x) (p u)) (miss : ¬ G.Adj x u) :
    (p x,p u) ∈ innerEdges G s b W \
      (innerEdges G t b (shadow (t b) p W)).image (Prod.map p p) := by
  refine mem_sdiff.mpr ⟨mem_cutEdges.mpr ⟨q.in_shadow (mem_sdiff.mpr ⟨xw,free⟩),
    (mem_shadow.mp uw).2,adj⟩,?_⟩
  rintro h
  obtain ⟨i,k,e⟩ := mem_image.mp h
  obtain ⟨a,c,g⟩ := mem_cutEdges.mp k
  have l := q.inj (mem_shadow.mp (mem_sdiff.mp a).1).1 (mem_shadow.mp xw).1 (Prod.mk.inj e).1
  have r := q.inj (mem_shadow.mp c).1 (mem_shadow.mp uw).1 (Prod.mk.inj e).2
  exact miss (l ▸ r ▸ g)

/-- A split of a transported set still costs four. Missing edges
are charged only to holes in the set being split. -/
theorem Projection.pays (linked : LinkedByWitnesses G (s b) W)
    (guard : P.Guard G r K t b B) (hit : (shadow (t b) p W ∩ B).Nonempty)
    (no : ¬ shadow (t b) p W ⊆ B) :
    4 ≤ ((exitSet G t b B).filter fun e => e.2 ∈ shadow (t b) p W).card +
      (W ∩ P.holes G r K t b).card := by
  let A := shadow (t b) p W
  let D := B.image p
  have iffB {v} (k : v ∈ t b) : p v ∈ D ↔ v ∈ B := by
    refine ⟨fun h => ?_,mem_image_of_mem p⟩
    obtain ⟨u,l,e⟩ := mem_image.mp h
    exact q.inj (guard.sub l) k e ▸ l
  obtain ⟨v,k⟩ := hit
  obtain ⟨h,l⟩ := mem_inter.mp k
  have meet : (W ∩ D).Nonempty :=
    ⟨p v,mem_inter.mpr ⟨(mem_shadow.mp h).2,mem_image_of_mem p l⟩⟩
  have out : ¬ W ⊆ D := fun g => no fun _ i =>
    (iffB (mem_shadow.mp i).1).mp (g (mem_shadow.mp i).2)
  obtain ⟨I,T,j,tw,yes,ne⟩ := linked D meet out
  let _ := Classical.decRel I.Adj
  have cost := j.critical.cut_sdiff (show T ∩ D ⊂ T from
    ⟨inter_subset_left,fun u => ne (u.trans inter_subset_right)⟩) yes
  rw [← card_cutEdges] at cost
  let E := (exitSet G t b B).filter fun e => e.2 ∈ A
  let L := innerEdges G s b W \ (innerEdges G t b A).image (Prod.map p p)
  let orient (e : V × V) := if e.1 ∈ D then e else e.swap
  have cover : cutEdges I (T ∩ D) (T \ (T ∩ D)) ⊆
      E.image (Prod.map p p) ∪ L.image orient := by
    rintro ⟨a,c⟩ k
    obtain ⟨v,z,e⟩ := mem_cutEdges.mp k
    obtain ⟨at',ad⟩ := mem_inter.mp v
    obtain ⟨ct,off⟩ := mem_sdiff.mp z
    have cd : c ∉ D := fun d => off (mem_inter.mpr ⟨ct,d⟩)
    obtain ⟨x,xt,rfl⟩ := q.has_preimage m sel sink path (sub (tw at'))
    obtain ⟨y,yt,rfl⟩ := q.has_preimage m sel sink path (sub (tw ct))
    have xb := (iffB xt).mp ad
    have yb := fun r => cd ((iffB yt).mpr r)
    have xa : x ∈ A := mem_shadow.mpr ⟨xt,tw at'⟩
    have ya : y ∈ A := mem_shadow.mpr ⟨yt,tw ct⟩
    have adj := j.edges e
    by_cases g : G.Adj x y
    · have free : x ∉ fixed G t b := by
        intro a
        apply yb
        apply guard.stay _ xb a _ yt g
        by_cases f : y ∈ fixed G t b
        · rw [q.pin_fixed a] at at'
          rw [q.pin_fixed f] at ct
          exact .inr ⟨s,sink _ path,cur,I,T,j,at',ct⟩
        exact .inl f
      exact mem_union_left _ (mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_cutEdges.mpr
        ⟨mem_sdiff.mpr ⟨xb,free⟩,mem_sdiff.mpr ⟨yt,yb⟩,g⟩,ya⟩,rfl⟩)
    apply mem_union_right
    by_cases a : x ∈ fixed G t b
    · have f : y ∉ fixed G t b := by
        intro t
        rw [q.pin_fixed a,q.pin_fixed t] at adj
        exact g adj
      exact mem_image.mpr ⟨(p y,p x),q.lost ya xa f adj.symm (fun h => g h.symm),
        by simp [orient,cd]⟩
    exact mem_image.mpr ⟨(p x,p y),q.lost xa ya a adj g,by simp [orient,ad]⟩
  rw [← q.missing_card m sel sink path cur base sub]
  exact cost.trans ((card_le_card cover).trans
    ((card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le)))

#print axioms Projection.pays
end ThreeEdges.Support.Policy
