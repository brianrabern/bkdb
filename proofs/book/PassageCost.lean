import PoolPassage

/-! # How many spares can one exterior release reach through fixed paths? -/
namespace ThreeEdges.Support.Policy.Offer
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.V3.Partition Relation GallaiForest
open ThreeEdges.Boundary.Links
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool} {K : Holds V}
    {Y W D A C : Finset V} {w i j z : V}

variable (o : P.Offer G r K s b w W) (m : Reverse.Minimum G)
    (sel : P.Selected G r K) (p : P.BestPaint G r K s b Y)
    (blank : o.high ∈ s b \ Y)

variable (sink : Sink (P.Move G r K b) s)
    {H : SimpleGraph V} [DecidableRel H.Adj] {U S : Finset V}

variable {u v k : V}

def Feeds (G : SimpleGraph V) [DecidableRel G.Adj] (s : Sides V) (b : Bool)
    (W : Finset V) (u i : V) :=
  ∃ C, Component G (fixed G s b) C ∧ (∃ z ∈ C, z ∉ W ∧ G.Adj i z) ∧ ∃ a ∈ C, G.Adj u a

omit [Fintype V] [DecidableRel H.Adj] in
/-- Stop at the first release on a path from a private contact. -/
theorem first_release (le : H ≤ G) (cn : ConnOn H U)
    (hit : ∃ z ∈ U, z ∈ fixed G s b \ W ∧ G.Adj i z)
    (live : ∃ u ∈ U, Release G (s b) u) :
    ∃ u ∈ U \ fixed G s b, Feeds G s b W u i := by
  obtain ⟨z,k,a,e⟩ := hit
  obtain ⟨f,n⟩ := mem_sdiff.mp a
  obtain ⟨C,h,l⟩ := component_exists G f
  obtain ⟨u,j,q⟩ := live
  by_contra no
  have walk (v) (p : Reach H U z v) : v ∈ C := by
    induction p with
    | refl => exact l
    | tail _ d ih =>
      have g := le d.1
      apply h.closed _ ih _ _ g
      exact by_contra fun r => no ⟨_,mem_sdiff.mpr ⟨d.2,r⟩,C,h,⟨z,l,n,e⟩,_,ih,g.symm⟩
  exact (mem_filter.mp (h.sub (walk _ (cn z k u j)))).2 q

include o m sel sink

/-- In a witness reached by k, no other parked spare's private
component occurs. A release in that witness can pay for one omission. -/
theorem only_one_other (uf : u ∉ fixed G s b) (hk : k ∈ o.pool) (used : Seen G (o.afterSwap k b) u)
    (hi : i ∈ o.pool) (hj : j ∈ o.pool) (ik : i ≠ k) (jk : j ≠ k)
    (a : Feeds G s b W u i) (d : Feeds G s b W u j) : i = j := by
  obtain ⟨J,T,f,ut⟩ := used
  have path := ReflTransGen.single (o.choose_spare m sel hk)
  have miss (q) (l : q ∈ o.pool) (r : q ≠ k)
      (C) (g : Component G (fixed G s b) C) (z) (t : z ∈ C) (n : z ∉ W) (e : G.Adj q z) :
      Disjoint C T := by
    have off : q ∉ o.afterSwap k b := by
      simp only [afterSwap,exchange,↓reduceIte,mem_insert,mem_erase]
      exact fun h => (o.sibling q l).away ((h.resolve_left r).2)
    exact (o.sibling q l).absent m sel sink g.sub g.conn t n e path off f
  obtain ⟨C,c,⟨z,t,n,e⟩,v,vc,h⟩ := a
  obtain ⟨L,g,⟨y,l,r,b'⟩,w',wl,s'⟩ := d
  have vt := Finset.disjoint_left.mp (miss i hi ik C c z t n e) vc
  have wt := Finset.disjoint_left.mp (miss j hj jk L g y l r b') wl
  by_cases eq : v = w'
  · have same := c.unique g vc (eq.symm ▸ wl)
    exact (o.sibling i hi).private_component m sel sink (o.sibling j hj)
      c.sub c.conn t n e (same.ge l) r b'
  have fixed' (v) (vf : v ∈ fixed G s b) : v ∈ o.afterSwap k b :=
    (mem_filter.mp ((fixed_eq m sel sink path).ge vf)).1
  have big := card_le_card (show insert v (insert w' (anchors G T u)) ⊆
      anchors G (o.afterSwap k b) u from
    insert_subset (mem_anchors.mpr ⟨fixed' _ (c.sub vc),h⟩)
      (insert_subset (mem_anchors.mpr ⟨fixed' _ (g.sub wl),s'⟩) (filter_subset_filter _ f.sub)))
  rw [card_insert_of_notMem (by simp [eq,mem_anchors,vt]),
    card_insert_of_notMem (by simp [mem_anchors,wt])] at big
  have cur := (o.ready.domain.along m sel path).cur
  have ru : Release G (o.afterSwap k b) u := by_contra fun n =>
    uf ((fixed_eq m sel sink path).le (mem_filter.mpr ⟨f.sub ut,n⟩))
  have top := ((cur.1.1.1 b).1.opposite (m.degree_le _) ru.1 ru.2).1
  have four := f.lower ut
  unfold degIn at top four
  omega

omit [DecidableRel H.Adj] in
/-- The owner of each release may be chosen arbitrarily among its
witnesses. Every spare outside the image needs its own release. -/
theorem charge (le : H ≤ G) (cn : ConnOn H U)
    (hits : ∀ i ∈ o.pool, ∃ z ∈ U, z ∈ fixed G s b \ W ∧ G.Adj i z)
    (live : ∃ u ∈ U, Release G (s b) u)
    (owner : V → V) (used : ∀ u ∈ U \ fixed G s b,
      owner u ∈ o.pool ∧ Seen G (o.afterSwap (owner u) b) u) :
    (o.pool \ (U \ fixed G s b).image owner).card ≤ (U \ fixed G s b).card := by
  let L := U \ fixed G s b
  let _ : Nonempty V := ⟨w⟩
  choose! f mem serves using fun i (h : i ∈ o.pool) => first_release le cn (hits i h) live
  have sub : (o.pool \ L.image owner).image f ⊆ L :=
    image_subset_iff.mpr fun i h => mem i (mem_sdiff.mp h).1
  have inj : Set.InjOn f ↑(o.pool \ L.image owner) := by
    intro i l j n e
    obtain ⟨hi,a⟩ := mem_sdiff.mp l
    obtain ⟨hj,b'⟩ := mem_sdiff.mp n
    have v := mem i hi
    have t := used _ v
    exact o.only_one_other m sel sink (mem_sdiff.mp v).2 t.1 t.2 hi hj
      (fun k => a (mem_image.mpr ⟨_,v,k.symm⟩))
      (fun k => b' (mem_image.mpr ⟨_,v,k.symm⟩))
      (serves _ hi) (e.symm ▸ serves j hj)
  exact (card_image_iff.mpr inj).ge.trans (card_le_card sub)

end ThreeEdges.Support.Policy.Offer
