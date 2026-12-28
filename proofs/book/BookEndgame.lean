import Exchanges
import Count
import Walk

/-! # The two cuts at first return

All hypotheses about a non-Ore witness are stated after the
prescriptions have been made. In particular we do not assume that the choices
are separated, that all lows are fixed, or that the witness is induced.
-/

namespace ThreeEdges
open Finset SimpleGraph BK9 BK9.V3

variable {I S J V : Type} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {B : Board I S J V} {s : S} {j : J} {p : Board.Bans I V}

/-- Each marked high either moves or pays with two private lows of
a detachable four. Work in the original witness throughout. -/
structure Reduction (B : Board I S J V) (G : SimpleGraph V) [DecidableRel G.Adj] (p : Board.Bans I V) (s : S) (j : J) where
  C : Census V
  H : SimpleGraph V
  dec : DecidableRel H.Adj
  shape : C.Shape H
  group : V → I
  mark : ∀ x ∈ C.high,
    (∃ T ⊆ C.low, T.card = 4 ∧ C.pick x ⊆ T ∧ ∀ v ∈ T, C.Thin H v) ∨
    B.active j (group x) x ∧ (∀ z ∈ C.pick x, B.Pick G p s (group x) x z) ∧
      (ColOn G ((B.vertices j).erase x) 4 → 2 ≤ (C.low \ B.fixed).card)
  fixed : C.triangles ⊆ B.fixed
  same : C.vertices = B.vertices j
  extra : ∀ v ∈ C.vertices, ∀ w ∈ C.vertices,
    G.Adj v w → ¬ H.Adj v w → v ∈ C.low ∧ v ∉ B.fixed

attribute [instance] Reduction.dec
namespace Reduction
variable (d : Reduction B G p s j)

theorem separated (atS : B.occurs s j) (sep : B.Separated G p s) :
    d.C.Separate := by
  let : DecidableRel d.H.Adj := d.dec
  intro x hx y hy ne
  refine disjoint_left.mpr fun z hz hw => ?_
  have unique (t : d.C.Thin d.H z) : False :=
    ne (card_le_one.mp t x (mem_anchors.mpr ⟨d.shape.active hx,(d.shape.sees x hx z hz).symm⟩)
      y (mem_anchors.mpr ⟨d.shape.active hy,(d.shape.sees y hy z hw).symm⟩))
  rcases d.mark x hx with ⟨_,_,_,sub,thin⟩|⟨a,p,_⟩
  · exact unique (thin _ (sub hz))
  rcases d.mark y hy with ⟨_,_,_,sub,thin⟩|⟨b,q,_⟩
  · exact unique (thin _ (sub hw))
  exact sep atS a b ne (p _ hz) (q _ hw)

theorem moving [Finite V] (atS : B.occurs s j) (sep : B.Separated G p s)
    {x} (hx : x ∈ d.C.high) :
    B.active j (d.group x) x ∧ (∀ z ∈ d.C.pick x, B.Pick G p s (d.group x) x z) ∧
      (ColOn G ((B.vertices j).erase x) 4 → 2 ≤ (d.C.low \ B.fixed).card) := by
  let : DecidableRel d.H.Adj := d.dec
  exact (d.mark x hx).resolve_left fun ⟨_,sub,size,_,thin⟩ =>
    (show False by have := (Census.slack d.shape (d.separated atS sep) sub thin).2; omega)

theorem one_low [Finite V] (atS : B.occurs s j) (sep : B.Separated G p s) :
    (d.C.low \ B.fixed).card ≤ 1 := by
  let : DecidableRel d.H.Adj := d.dec
  have bound := (Census.slack d.shape (d.separated atS sep) (empty_subset _) (by simp)).1
  apply le_trans (card_le_card ?_) bound
  intro z hz
  obtain ⟨low,no⟩ := mem_sdiff.mp hz
  refine mem_sdiff.mpr ⟨low,fun h => no ?_⟩
  rcases mem_union.mp h with m | m
  · obtain ⟨x,hx,hz⟩ := mem_biUnion.mp m
    exact ((d.moving atS sep hx).2.1 z hz).1
  exact d.fixed m

include d
/-- An omitted edge needs two distinct releasing lows. The same
is true of a return, by counting on both sides of the replacement. -/
theorem impossible [Finite V] (atS : B.occurs s j)
    (sep : B.Separated G p s) : False := by
  classical
  let : DecidableRel d.H.Adj := d.dec
  have low := d.one_low atS sep
  have induced : ∀ v ∈ d.C.vertices, ∀ w ∈ d.C.vertices, G.Adj v w → d.H.Adj v w := by
    intro v hv w hw e
    by_contra no
    exact e.ne (card_le_one.mp low v (mem_sdiff.mpr (d.extra v hv w hw e no)) w
      (mem_sdiff.mpr (d.extra w hw v hv e.symm (fun h => no h.symm))))
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < d.C.high.card by have := d.shape.large; omega)
  have old := (mem_sdiff.mp (d.shape.active hx)).1
  have need := (d.moving atS sep hx).2.2
  rw [← d.same] at need
  apply (show ¬ 2 ≤ (d.C.low \ B.fixed).card by omega)
  apply need
  exact colOn_of_subgraph (d.shape.critical.vertex x old) Subset.rfl
    (fun v hv w hw => induced v (mem_of_mem_erase hv) w (mem_of_mem_erase hw))

end Reduction

/-- The alternatives concern one witness and any compatible prescriptions. -/
def Board.Inputs (B : Board I S J V) (G : SimpleGraph V) [DecidableRel G.Adj] :=
  B.Rules G ∧ ∀ p s j, B.Keeps p s → B.occurs s j →
    (∃ L x, Nonempty (Terminal G ((B.vertices j).erase x) L x)) ∨ Nonempty (Reduction B G p s j)

/-- One position is free of all witnesses. -/
theorem Board.clear [Fintype I] [DecidableEq I] [Fintype V] [Nonempty S] (inputs : B.Inputs G) :
    ∃ s, ∀ j, ¬ B.occurs s j := by
  obtain ⟨p,s,ok,sep⟩ := Board.separate inputs.1
  refine ⟨s,?_⟩
  intro j occurs
  rcases inputs.2 p s j ok occurs with ⟨_,_,⟨p⟩⟩ | nonOre
  · exact p.impossible
  · obtain ⟨d⟩ := nonOre
    exact d.impossible occurs sep

#print axioms Board.clear
end ThreeEdges
