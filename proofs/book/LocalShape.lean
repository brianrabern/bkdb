import BoardWitness

/-! # From a local suppression and census to the full board reduction -/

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


/-- Data solely about one witness. The chosen neighbours can be any
two surviving fixed low neighbours of each active high. No decorations,
walks, trial laws or simultaneous choices are required here. -/
structure LocalShape (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Sides V) (b : Bool) (J : SimpleGraph V) [DecidableRel J.Adj] (W : Finset V) where
  C : Census V
  H : SimpleGraph V
  dec : DecidableRel H.Adj
  live : ∀ x ∈ C.high, P.Live G s b J W x
  shape : ∀ pick, (∀ x ∈ C.high, Choices G s b J W x (pick x)) →
    ({C with pick := pick} : Census V).Shape H
  triangles : C.once ∪ C.twice ⊆ W ∩ fixed G s b
  original : ∀ z ∈ fixed G s b, ∀ w ∈ fixed G s b, H.Adj z w → G.Adj z w
  ends : Finset V
  low : ends ⊆ C.low
  high : ∀ x ∈ ends, x ∈ W ∧ 5 ≤ degIn J W x
  restore : ends = ∅ → C.vertices = W ∧ H = J

attribute [instance] LocalShape.dec

namespace Layout.Report
variable {l : P.Layout G r K b h} (j : l.Report)
    (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) h.val)
include m sel sink

theorem reduce (d : P.LocalShape G j.pos.state.val b j.graph j.vertices) :
    Nonempty (ThreeEdges.Reduction l.board G j) := by
  classical
  choose! key pick active data good using fun x hx => j.choices m sel sink (d.live x hx)
  let C : Census V := {d.C with pick := pick}
  have shape : C.Shape d.H := d.shape pick data
  have c := j.pos.state.property.1.1.1
  have eq := boardFixed_eq m sel sink j.pos.path
  have fixed_now {v} (f : v ∈ l.board.fixed) : v ∈ fixed G j.pos.state.val b :=
    boardFixed_sub (eq.ge f)
  have chosen : C.chosen ⊆ fixed G j.pos.state.val b := by
    intro z hz
    obtain ⟨x,hx,k⟩ := mem_biUnion.mp hz
    exact (data x hx).2 z k |>.1
  have lower (empty : d.ends = ∅) (v) (vw : v ∈ j.vertices) (no : v ∉ C.low) :
      5 ≤ degIn j.graph j.vertices v := by
    obtain ⟨same,id⟩ := d.restore empty
    have h := shape.other v (mem_sdiff.mpr ⟨same.ge vw,no⟩)
    change degIn d.H d.C.vertices v = 5 at h
    rw [same] at h
    have e : anchors d.H j.vertices v = anchors j.graph j.vertices v := by
      ext u
      simp only [mem_anchors,id]
    unfold degIn at h ⊢
    rw [e] at h
    exact h.ge
  refine ⟨⟨C,d.H,d.dec,shape,key,active,good,fun _ a _ k => d.original _ (chosen a) _ (chosen k),
    ?_,d.ends,d.low,?_,fun e => (d.restore e).1,?_,?_⟩⟩
  · intro z hz
    obtain ⟨zw,f⟩ := mem_inter.mp (d.triangles hz)
    exact eq.le (boardFixed_mem m c j.witness zw f)
  · apply Finset.disjoint_left.mpr
    intro v hv f
    obtain ⟨vw,hi⟩ := d.high _ hv
    exact (mem_filter.mp (fixed_now f)).2 ⟨j.witness.sub vw,
      (j.witness.saturated (c b).1 (m.degree_le _) vw hi).1⟩
  · intro empty v hv w hw e miss
    obtain ⟨same,id⟩ := d.restore empty
    rw [id] at miss
    have vw := same.le hv
    have om := j.witness.omitted (c b).1 (m.degree_le _) vw (same.le hw) e miss
    exact ⟨Classical.byContradiction (fun no => by
      have := lower empty v vw no
      exact (by rw [om.1] at this; omega)),fun f =>
        (mem_filter.mp (fixed_now f)).2 ⟨j.witness.sub vw,om.2.2.1⟩⟩
  intro empty x hx
  apply j.exchange_walk m sel sink (active x hx)
  intro v vw rv out
  have no : v ∉ C.low := fun low => out (mem_sdiff.mpr
    ⟨low,fun f => (mem_filter.mp (fixed_now f)).2 rv⟩)
  exact (lower empty v vw no).trans (card_le_card (j.witness.anchors_le v))

#print axioms reduce
end Layout.Report
end ThreeEdges.Support.Policy
