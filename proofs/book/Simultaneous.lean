import Pendant

/-! # Local replacements on the ordinary positions of the sink -/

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


structure Position (h : P.State G r K) (b : Bool) where
  state : P.State G r K
  path : ReflTransGen (P.Move G r K b) h.val state.val

noncomputable abbrev Position.row (q : Position h b) (D : Finset V) :=
  occupantsHere G q.state.val b D

structure Report (h : P.State G r K) (b : Bool) where
  pos : Position h b
  graph : SimpleGraph V
  dec : DecidableRel graph.Adj
  vertices : Finset V
  witness : Witness G (pos.state.val b) graph vertices

attribute [instance] Report.dec

noncomputable def board (h : P.State G r K) (b : Bool) :
    Board (Finset V) (Position h b) (Report h b) V where
  member := Position.row
  pool q D T := P.Ready G r K q.state.val b (q.row D) D T
  fixed := fixed G h.val b
  qualifies q D T z := z ∉ D ∧ degIn G (q.row D ∪ T) z ≤ (q.row D).card
  occurs p j := j.pos = p
  vertices := Report.vertices
  active j D x := x ∈ j.pos.row D ∧ Surviving j.graph j.vertices x ∧
    ∃ y ∈ j.pos.row D, HighAt j.graph j.vertices y ∧ j.graph.Adj x y

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) h.val)
include m sel sink

theorem Report.full (j : Report h b) (xw : x ∈ j.vertices) (hi : 5 ≤ degIn j.graph j.vertices x) :
    (board h b).Full G j x := by
  classical
  intro z hz e
  have f := (fixed_eq m sel sink j.pos.path).ge hz
  have zs := (mem_filter.mp f).1
  have sat := j.witness.saturated (j.pos.state.property.1.1.1 b).1 (m.degree_le _) xw hi
  exact (mem_anchors.mp (sat.2.2.1.ge (mem_anchors.mpr ⟨zs,e⟩))).1

theorem rules : (board h b).Rules G := by
  classical
  constructor
  · rintro p j D x occurs ⟨hx,sx,y,hy,sy,e⟩
    change j.pos = p at occurs
    subst p
    exact ⟨hx,j.full m sel sink sx.1 sx.2.1,y,hy,e.ne.symm,j.full m sel sink sy.1 sy.2.ge⟩
  · exact fun a => a.size.symm
  · intro p D T x a hx hit
    exact Finset.disjoint_left.mp (p.state.property.1.1.1 b).1.disj (a.here hx) (a.away hit)
  · intro p j D T x z occurs rd hx qual e
    change j.pos = p at occurs
    subst p
    exact rd.excludes m sel hx qual.1 e qual.2 j.witness
  intro p j D T x w occurs act rd hw
  change j.pos = p at occurs
  subst p
  obtain ⟨hx,sx,y,hy,_,xy⟩ := act
  change P.Ready G r K j.pos.state.val b (j.pos.row D) D T at rd
  have move := rd.domain.exchange_high m sel (mem_union_left _ hx)
    (mem_union_right _ hw) (rd.away hw) j.witness sx.1 sx.2.1
    ⟨y,rd.domain.release _ (mem_union_left _ hy) (rd.here hy),j.witness.edges xy⟩ (.inl sx.2.2)
  let t := exchange j.pos.state.val b x w
  have cur : (P.chosen G r).current K t := by
    obtain ⟨_,_,_,_,_,_,_,next⟩ := move
    exact next
  let q : Position h b := ⟨⟨t,cur⟩,j.pos.path.tail move⟩
  have same : fixed G t b = fixed G j.pos.state.val b :=
    (fixed_eq m sel sink q.path).trans (fixed_eq m sel sink j.pos.path).symm
  obtain ⟨next,eq⟩ := rd.turn m sel hx hw move
  have size : (insert w ((j.pos.row D).erase x)).card = (j.pos.row D).card := by
    rw [card_insert_of_notMem (fun h => Finset.disjoint_right.mp
      (j.pos.state.property.1.1.1 b).1.disj (rd.away hw) (rd.here (mem_of_mem_erase h))),
      card_erase_add_one hx]
  have row : insert w ((j.pos.row D).erase x) = q.row D :=
    rd.full_row m sel same rfl next size
  refine ⟨q,?_,?_,?_,?_⟩
  · intro E v hv ne
    obtain ⟨k,no⟩ := mem_sdiff.mp hv
    obtain ⟨vd,vs⟩ := mem_inter.mp k
    refine mem_sdiff.mpr ⟨mem_inter.mpr ⟨vd,?_⟩,fun z => no (same.le z)⟩
    change v ∈ exchange j.pos.state.val b x w b
    simp [exchange,vs,ne]
  · intro E U ne old
    change P.Ready G r K j.pos.state.val b (j.pos.row E) E U at old
    have dis := old.separate m sel rd ne
    have fresh := old.untouched m sel move
      (fun k => Finset.disjoint_left.mp dis (mem_union_left _ k) (mem_union_left _ hx))
      (fun k => Finset.disjoint_left.mp dis (mem_union_right _ k) (mem_union_right _ hw))
    have sameRow : j.pos.row E = q.row E := old.full_row m sel same rfl fresh rfl
    refine ⟨?_,fun z v => ?_⟩
    · change P.Ready G r K t b (q.row E) E U
      rwa [← sameRow]
    exact ⟨v.1,by rw [← sameRow]; exact v.2⟩
  · change P.Ready G r K t b (q.row D) D (insert x (T.erase w))
    rwa [← row]
  intro z v
  refine ⟨v.1,?_⟩
  rw [← row,eq,size]
  exact v.2

#print axioms rules
end ThreeEdges.Support.Policy
