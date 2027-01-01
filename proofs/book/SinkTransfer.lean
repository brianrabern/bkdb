import SinkLists

/-! # Colour once, then compare all positions and all witnesses -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.V3.Partition Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t u : Sides V} {b : Bool} {K : Holds V}
    {C D A B Q R W T : Finset V} {v w x y z i : V}
    {J : SimpleGraph V} [DecidableRel J.Adj] {c : V → ℕ}

variable {p : V → V} {d : V → ℕ}

/-- Colours follow the bijection of releases. The projection points
from the coloured reference s towards the position t being tested. -/
structure Carried (G : SimpleGraph V) [DecidableRel G.Adj] (s t : Sides V)
    (b : Bool) (c d : V → ℕ) (p : V → V) : Prop where
  map : Projection G t s b p
  paint : FourOn G (releaseSetAt G t b) d
  same : ∀ x ∈ releaseSetAt G s b, d (p x) = c x

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) s)
    (path : ReflTransGen (P.Move G r K b) s t)
include m sel sink path

theorem carry (paint : FourOn G (releaseSetAt G s b) c) :
    ∃ p d, Carried G s t b c d p := by
  obtain ⟨p,q⟩ := sink_projection m sel (sink_again sink path) (sink _ path)
  have inv (x) : ∃ y, x ∈ t b → y ∈ s b ∧ p y = x := by
    by_cases h : x ∈ t b
    · obtain ⟨y,k,e⟩ := q.has_preimage m sel (sink_again sink path) (sink _ path) h
      exact ⟨y,fun _ => ⟨k,e⟩⟩
    exact ⟨x,fun a => (h a).elim⟩
  choose f hf using inv
  have old (x) (h : x ∈ releaseSetAt G t b) : f x ∈ releaseSetAt G s b := by
    obtain ⟨k,n⟩ := mem_sdiff.mp h
    obtain ⟨l,e⟩ := hf x k
    exact mem_sdiff.mpr ⟨l,fun a => n (e ▸ (q.fixed_iff _ l).mpr a)⟩
  refine ⟨p,c ∘ f,q,⟨fun x h => paint.bound _ (old x h),?_⟩,?_⟩
  · intro x h y k e
    apply paint.valid _ (old x h) _ (old y k)
    apply q.reflect m sel (sink_again sink path) (sink _ path)
      (mem_sdiff.mp (old x h)).1 (mem_sdiff.mp (old y k)).1
      (fun a => ((mem_sdiff.mp (old x h)).2 a).elim)
      (fun a => ((mem_sdiff.mp (old y k)).2 a).elim)
    rwa [(hf x (mem_sdiff.mp h).1).2,(hf y (mem_sdiff.mp k).1).2]
  intro x h
  have l := (mem_sdiff.mp h).1
  have k := hf _ (q.maps _ l)
  exact congrArg c (q.inj k.1 l k.2)

/-- With the boundary colours fixed, every new obstruction outside
the erased set has to spend a hole on an actual colour conflict. -/
theorem Carried.conflict (a : Carried G s t b c d p)
    (col : FourOn G (slice G s b (D \ B)) c) (df : D ⊆ fixed G s b)
    (rej : Refuses G (releaseSetAt G t b) D d C) (off : Disjoint C B)
    (seen : ∀ v ∈ C, Seen G (t b) v) :
    ∃ v ∈ C, v ∈ P.holes G r K s b ∧
      ∃ x ∈ releaseSetAt G s b, x ∉ t b ∧ p x ∉ s b ∧
        ¬ G.Adj v x ∧ G.Adj v (p x) ∧ c v = c x := by
  have inc (v) (h : v ∈ C) : v ∈ slice G s b (D \ B) :=
    mem_union_right _ (mem_sdiff.mpr ⟨rej.comp.sub h,disjoint_left.mp off h⟩)
  have hit : ∃ v ∈ C, ∃ y ∈ anchors G (releaseSetAt G t b) v, d y = c v := by
    by_contra! no
    refine rej.fail ⟨c,fun v k => mem_sdiff.mpr
      ⟨mem_range.mpr (col.bound _ (inc v k)),?_⟩,fun v h w k => col.valid _ (inc v h) _ (inc w k)⟩
    rintro h
    obtain ⟨y,l,e⟩ := mem_image.mp h
    exact no v k y l e
  obtain ⟨v,vc,y,k,e⟩ := hit
  obtain ⟨yr,vy⟩ := mem_anchors.mp k
  obtain ⟨yt,yn⟩ := mem_sdiff.mp yr
  have q := a.map
  obtain ⟨x,xs,rfl⟩ := q.has_preimage m sel (sink_again sink path) (sink _ path) yt
  have xr : x ∈ releaseSetAt G s b := mem_sdiff.mpr
    ⟨xs,fun f => yn ((q.fixed_iff _ xs).mpr f)⟩
  have eq := e.symm.trans (a.same x xr)
  have miss : ¬ G.Adj v x := fun g => col.valid _ (inc v vc) x (mem_union_left _ xr) g eq
  have xt : x ∉ t b := fun h => miss (by rwa [q.pins x xs h] at vy)
  have ys : p x ∉ s b := fun h => xt ((q.inj h xs (q.pins _ h yt)) ▸ yt)
  refine ⟨v,vc,?_,x,xr,xt,ys,miss,vy,eq⟩
  have vf := df (rej.comp.sub vc)
  have sub : (anchors G (s b) v).image p ⊂ anchors G (t b) v := by
    constructor
    · intro y h
      obtain ⟨u,l,rfl⟩ := mem_image.mp h
      obtain ⟨us,vu⟩ := mem_anchors.mp l
      refine mem_anchors.mpr ⟨q.maps _ us,?_⟩
      by_cases f : u ∈ fixed G s b
      · rwa [q.pin_fixed f]
      have g := q.edge v (mem_filter.mp vf).1 (fun _ => seen v vc) u us (fun k => (f k).elim) vu
      rwa [q.pin_fixed vf] at g
    intro le
    obtain ⟨u,l,ux⟩ := mem_image.mp (le (mem_anchors.mpr ⟨yt,vy⟩))
    exact miss ((q.inj (mem_anchors.mp l).1 xs ux) ▸ (mem_anchors.mp l).2)
  have lt := card_lt_card sub
  rw [card_image_of_injOn (q.inj.mono (by exact_mod_cast (show anchors G (s b) v ⊆ s b from filter_subset ..)))] at lt
  exact mem_hole_iff.mpr ⟨vf,t,path,lt⟩

#print axioms carry
#print axioms Carried.conflict
end ThreeEdges.Support.Policy
