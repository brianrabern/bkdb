import ExteriorPair

/-! # A lone high is lost to every rival. -/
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

variable (g : o.ReturnOn S j L R) (h : Component G (S \ D) U) (off : Disjoint U W)
    (touch : ∃ v ∈ D, ∃ y ∈ U, G.Adj v y)

include m sel sink a f g h

theorem ReturnOn.loses_two {B : Finset V} (k : u ∈ U) (t : u ∈ T)
    (bu : B ⊆ U) (bt : B ⊆ T) (br : Disjoint B R) (miss : 2 ≤ degIn J B u) : u ∉ R := by
  intro r
  have two : 1 < (anchors J B u).card := miss
  obtain ⟨x,l,y,n,d⟩ := one_lt_card.mp two
  obtain ⟨p,e⟩ := mem_anchors.mp l
  obtain ⟨q,b⟩ := mem_anchors.mp n
  have out : u ≠ i := fun eq => (o.sibling i f.spare).away
    (eq ▸ mem_of_mem_erase (a.here (mem_sdiff.mp (h.sub k)).1))
  exact d ((g.outlet m sel sink a f h r (mem_erase.mpr ⟨out,t⟩) (bt p)
    (bu p) (disjoint_left.mp br p) e).2 _ (bu q)
    (disjoint_left.mp br q) (f.wit.edges b))

include off
theorem ReturnOn.lone_private (diff : i ≠ j) (hu : u ∈ U) (high : HighAt J T u)
    (only : ∀ v ∈ U, HighAt J T v → v = u) : u ∉ R := by
  obtain ⟨A,B,p,bu,low⟩ := f.lone_pair m sel sink a h off hu high only
  have cur := (o.ready.domain.along m sel (.single (o.choose_spare m sel f.spare))).cur
  obtain ⟨cl,ci,cu⟩ := LowShore.low_child f.wit.critical (capJ m cur f.wit) p low
  have hit : anchors J B i ⊆ B := filter_subset ..
  have dis : Disjoint (anchors J B i) R := by
    apply Finset.disjoint_left.mpr
    intro v k r
    have e := (mem_anchors.mp k).2
    exact diff (g.private_owner m sel sink f.spare r
      (f.contact_fixed m sel a h off (bu (hit k)) e) (f.wit.edges e))
  have all : Disjoint B R := by
    apply Finset.disjoint_left.mpr
    intro v k r
    apply f.loses_two m sel sink a g h (bu k) (p.rsub k) (hit.trans bu) (hit.trans p.rsub) dis _ r
    apply ci.trans
    apply card_le_card
    intro w l
    exact mem_anchors.mpr ⟨l,cl _ k _ (hit l) (fun eq => disjoint_left.mp dis l (eq ▸ r))⟩
  exact f.loses_two m sel sink a g h hu high.1 bu p.rsub all cu

include touch
theorem ReturnOn.profile (diff : i ≠ j) :
    (∃ v ∈ U, HighAt J T v) ∧ 2 ≤ ((U ∩ R).filter (Outlet G s b U T J)).card := by
  obtain ⟨v,k,t,l,e⟩ := f.private_hit m sel sink a h off touch
  obtain ⟨y,w,hi,_⟩ := f.high_from m sel sink a g diff h t k l e
  obtain ⟨z,d,r,n,q⟩ := g.private_hit m sel sink a h off touch
  exact ⟨⟨y,w,hi⟩,f.two_outlets m sel sink a g h diff.symm r d n q⟩

#print axioms ReturnOn.lone_private
#print axioms ReturnOn.profile
end ThreeEdges.Support.Policy.Offer
