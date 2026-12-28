import Exchanges
import Count
import Walk

/-! # The three-edge endgame

All hypotheses about a non-Ore witness are stated before prescribing
the sides of conflicting highs. In particular we do not assume that the choices
are separated, that all lows are fixed, or that the witness is induced.
-/

namespace ThreeEdges
open Finset SimpleGraph BK9 BK9.V3

variable {A I S J V : Type} [Fintype A] [DecidableEq I] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {B : Board A I S J V} {s : S} {j : J}

/-- Each marked high either moves or pays with two private lows of
a detachable four. Work in the original witness throughout. -/
structure Reduction (B : Board A I S J V) (G : SimpleGraph V) [DecidableRel G.Adj] (j : J) where
  C : Census V
  H : SimpleGraph V
  dec : DecidableRel H.Adj
  shape : C.Shape H
  group : V → I
  mark : ∀ x ∈ C.high,
    (∃ T ⊆ C.low, T.card = 4 ∧ C.pick x ⊆ T ∧ ∀ v ∈ T, C.Thin H v) ∨
    B.active j (group x) x ∧ ∀ z ∈ C.pick x, B.Pick G (group x) x z
  fixed : C.once ∪ C.twice ⊆ B.fixed
  together : ∀ T ∈ C.single, ∀ v ∈ T, ∀ w ∈ T, B.Together v w
  same : C.vertices = B.vertices j
  extra : ∀ v ∈ C.vertices, ∀ w ∈ C.vertices,
    G.Adj v w → ¬ H.Adj v w → v ∈ C.low ∧ v ∉ B.fixed
  exchange : ∀ x ∈ C.high, B.active j (group x) x →
    ∃ (p : Walk G ((B.vertices j).erase x) (C.low \ B.fixed) x) (a : A) (t : S),
      B.group a = group x ∧ B.spare t a = x ∧
      ∀ v ∈ B.member t (B.group a), v ∉ B.fixed ∧ p.trial v x

attribute [instance] Reduction.dec
namespace Reduction
variable (d : Reduction B G j)

omit [Fintype A] [DecidableEq I] in
theorem separated (atS : B.occurs s j) (sep : B.Separated G s) :
    d.C.Separate d.H := by
  intro x hx y hy ne z hz w hw
  rcases d.mark x hx with ⟨_,_,_,sub,thin⟩|⟨a,p⟩
  · exact .inl (thin _ (sub hz))
  rcases d.mark y hy with ⟨_,_,_,sub,thin⟩|⟨b,q⟩
  · exact .inr (.inl (thin _ (sub hw)))
  have out := sep atS a b ne (p _ hz) (q _ hw)
  exact .inr (.inr ⟨fun e => out (e ▸ fun _ _ _ => Iff.rfl),
    fun T ht vt wt => out (d.together T ht z vt w wt)⟩)

omit [Fintype A] [DecidableEq I] in
theorem moving [Finite V] (atS : B.occurs s j) (sep : B.Separated G s)
    {x} (hx : x ∈ d.C.high) :
    B.active j (d.group x) x ∧ ∀ z ∈ d.C.pick x, B.Pick G (d.group x) x z := by
  let : DecidableRel d.H.Adj := d.dec
  exact (d.mark x hx).resolve_left fun ⟨_,sub,size,_,thin⟩ =>
    Census.no_four d.shape (d.separated atS sep) sub size thin

omit [Fintype A] [DecidableEq I] in
theorem fixed_lows [Finite V] (atS : B.occurs s j) (sep : B.Separated G s) :
    d.C.low ⊆ B.fixed := by
  let : DecidableRel d.H.Adj := d.dec
  have cov := Census.all_covered d.shape (d.separated atS sep)
  intro z hz
  rcases mem_union.mp (cov hz) with m | m
  · rcases mem_union.mp m with c | c
    · obtain ⟨x,hx,hz⟩ := mem_biUnion.mp c
      exact ((d.moving atS sep hx).2 z hz).1
    · exact d.fixed (mem_union_left _ c)
  · exact d.fixed (mem_union_right _ m)

include d
/-- With all lows fixed, criticality
colours the old shore. The two choices consume two of the five places
of the departing high. -/
theorem impossible [Finite V] (rules : B.Rules G) (atS : B.occurs s j)
    (sep : B.Separated G s) : False := by
  classical
  let : DecidableRel d.H.Adj := d.dec
  have low := d.fixed_lows atS sep
  have induced : ∀ v ∈ d.C.vertices, ∀ w ∈ d.C.vertices, G.Adj v w → d.H.Adj v w := by
    intro v hv w hw e
    by_contra no
    obtain ⟨m,rel⟩ := d.extra v hv w hw e no
    exact rel (low m)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < d.C.high.card by have := d.shape.large; omega)
  have old := (mem_sdiff.mp (d.shape.active hx)).1
  have col : ColOn G (d.C.vertices.erase x) 4 :=
    colOn_of_subgraph (d.shape.critical.vertex x old) Subset.rfl
      (fun v hv w hw => induced v (mem_of_mem_erase hv) w (mem_of_mem_erase hw))
  have max : degIn G (d.C.vertices.erase x) x ≤ 5 := by
    rw [← d.shape.other x (d.shape.active hx)]
    apply card_le_card
    intro y hy
    obtain ⟨m,e⟩ := mem_anchors.mp hy
    exact mem_anchors.mpr ⟨mem_of_mem_erase m,induced _ old _ (mem_of_mem_erase m) e⟩
  obtain ⟨p,a,t,group,spare,trial⟩ := d.exchange x hx (d.moving atS sep hx).1
  have missed : ∀ z ∈ d.C.pick x, p.Misses z := by
    intro z hz
    have pick := (d.moving atS sep hx).2 z hz
    have qualify : B.Pick G (B.group a) (B.spare t a) z := by rwa [spare,group]
    obtain ⟨v,hv,no⟩ := Board.missing rules qualify
    exact ⟨v,x,(trial v hv).2,fun e => (trial v hv).1 (e ▸ pick.1),pick.2.2,no⟩
  obtain ⟨W,T,K,r,absent⟩ := p.stop missed
  have near : d.C.pick x ⊆ anchors G (d.C.vertices.erase x) x := by
    intro z hz
    have adj := ((d.moving atS sep hx).2 z hz).2.2
    exact mem_anchors.mpr ⟨mem_erase.mpr ⟨adj.ne.symm,
      d.shape.lows (d.shape.targets (mem_biUnion.mpr ⟨x,hx,hz⟩))⟩,adj⟩
  rw [← d.same] at r
  have cut := r.budget col near absent
  rw [d.shape.two x hx,sdiff_eq_empty_iff_subset.mpr low,card_empty] at cut
  omega

end Reduction

/-- Every group in this family already has its permanent places.
The two alternatives describe the local geometry of one witness. -/
def Board.Inputs (B : Board A I S J V) (G : SimpleGraph V) [DecidableRel G.Adj] :=
  B.Rules G ∧ ∀ s j, B.occurs s j →
    (∃ L x, Nonempty (Terminal G ((B.vertices j).erase x) L x)) ∨ Nonempty (Reduction B G j)

/-- One position is free of all witnesses. -/
theorem Board.clear [Nonempty S] [Nonempty V] [Finite V] (inputs : B.Inputs G) :
    ∃ s, ∀ j, ¬ B.occurs s j := by
  obtain ⟨s,sep⟩ := Board.separate inputs.1
  refine ⟨s,?_⟩
  intro j occurs
  rcases inputs.2 s j occurs with ⟨_,_,⟨p⟩⟩ | nonOre
  · exact p.impossible
  · obtain ⟨d⟩ := nonOre
    exact d.impossible inputs.1 occurs sep

#print axioms Board.clear
end ThreeEdges
