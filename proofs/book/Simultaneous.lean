import Advance

/-! # The exchange rules on one simultaneous board -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {x y w z : V} {R Q D E : Finset V}
open BK9.V3
variable {J : SimpleGraph V} [DecidableRel J.Adj] {W X Y C T : Finset V}
    {K : Holds V} {u v : V}

open Relation
variable {t : Sides V} {h : P.State G r K}

namespace Layout
variable (l : P.Layout G r K b h)


structure Report where
  pos : l.Position
  graph : SimpleGraph V
  dec : DecidableRel graph.Adj
  vertices : Finset V
  witness : Witness G (pos.state.val b) graph vertices

attribute [instance] Report.dec

def Active (j : l.Report) (D : Finset V) (x : V) :=
  D ∈ l.keys ∧ x ∈ j.pos.row D ∧ Surviving j.graph j.vertices x ∧
    ∃ y ∈ j.pos.row D, HighAt j.graph j.vertices y ∧ j.graph.Adj x y

noncomputable def board : Board l.Place (Finset V) l.Position l.Report V where
  group := l.label
  member := Position.row
  spare := Position.seat
  fixed := fixed G h.val b
  qualifies D z := z ∉ D ∧ degIn G (l.domain D) z ≤ (l.pool D).card + 1
  occurs p j := j.pos = p
  vertices := Report.vertices
  active := l.Active

theorem places (hd : D ∈ l.keys) : (l.board.places D).card = (l.pool D).card := by
  classical
  let f (a : l.Place) := a.val.2
  have key {a : l.Place} (ha : a ∈ l.board.places D) : a.val.1 = D := (mem_filter.mp ha).2
  have inj : Set.InjOn f ↑(l.board.places D) := by
    intro a ha c hc eq
    exact Subtype.ext (Prod.ext ((key ha).trans (key hc).symm) eq)
  rw [← card_image_of_injOn inj]
  congr 1
  ext v
  constructor
  · intro hv
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    rw [← key ha]
    exact a.property.2
  intro hv
  exact mem_image.mpr ⟨⟨(D,v),hd,hv⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩

variable {l}
variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) h.val)
include m sel sink

theorem Report.full (j : l.Report) (xw : x ∈ j.vertices) (hi : 5 ≤ degIn j.graph j.vertices x) :
    l.board.Full G j x := by
  classical
  intro z hz e
  have f := (fixed_eq m sel sink j.pos.path).ge hz
  have zs := (mem_filter.mp f).1
  have sat := j.witness.saturated (j.pos.state.property.1.1.1 b).1 (m.degree_le _) xw hi
  exact (mem_anchors.mp (sat.2.2.1.ge (mem_anchors.mpr ⟨zs,e⟩))).1

theorem rules (l : P.Layout G r K b h) : l.board.Rules G := by
  classical
  constructor
  · intro p a hx
    have rd := p.ready _ a.property.1
    exact Finset.disjoint_left.mp (p.state.property.1.1.1 b).1.disj
      (rd.here hx) (rd.away (p.seat_mem a))
  · intro p a z hz
    let D := l.label a
    change ((insert (p.seat a) (p.row D)).filter (G.Adj z)).card ≤ (p.row D).card
    rw [p.size a.property.1]
    apply le_trans _ hz.2
    apply card_le_card
    apply filter_subset_filter
    change insert (p.seat a) (p.row D) ⊆ l.domain D
    rw [← p.span D a.property.1]
    exact insert_subset (mem_union_right _ (p.seat_mem a)) subset_union_left
  · intro p j a z occurs f zw e u hu
    change j.pos = p at occurs
    subst p
    have rd := j.pos.ready _ a.property.1
    have hw := j.pos.seat_mem a
    have tr := rd.domain.trial m sel (mem_union_left _ hu) (rd.here hu)
      (mem_union_right _ hw) (rd.away hw)
    have fixed := (fixed_eq m sel sink j.pos.path).ge f
    exact tr.sees m sel j.witness zw (fun eq => (mem_filter.mp fixed).2 (eq.symm ▸ tr.rel)) e
  · intro p j D x occurs act
    change j.pos = p at occurs
    subst p
    exact ⟨act.2.1,j.full m sel sink act.2.2.1.1 act.2.2.1.2.1⟩
  · intro p j D x occurs act
    change j.pos = p at occurs
    subst p
    obtain ⟨y,hy,sy,e⟩ := act.2.2.2
    exact ⟨y,hy,e.ne.symm,j.full m sel sink sy.1 sy.2.ge⟩
  · intro p j D x _ act
    exact (p.size act.1).trans (congrArg (· + 1) (l.places act.1).symm)
  intro p j D x occurs act a eq
  change j.pos = p at occurs
  subst p D
  obtain ⟨hd,hx,sx,y,hy,_,xy⟩ := act
  have rd := j.pos.ready _ hd
  have hw := j.pos.seat_mem a
  have move := rd.domain.exchange_high m sel (mem_union_left _ hx)
    (mem_union_right _ hw) (rd.away hw) j.witness sx.1 sx.2.1
    ⟨y,rd.domain.release _ (mem_union_left _ hy) (rd.here hy),j.witness.edges xy⟩ (.inl sx.2.2)
  obtain ⟨q,_,seat,other,stay⟩ := j.pos.advance m sel sink a hx move
  exact ⟨q,seat,other,stay⟩

#print axioms rules
end Layout
end ThreeEdges.Support.Policy
