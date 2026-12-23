import Exchanges
import Count
import Walk

/-! # The three-edge endgame

All hypotheses about a non-Ore witness are stated before optimizing
the arrow diagram. In particular we do not assume that the choices
are separated, that all lows are fixed, or that the witness is induced.
-/

namespace ThreeEdges
open Finset SimpleGraph BK9 BK9.V3

variable {A I S J V : Type} [Fintype A] [DecidableEq I] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {B : Board A I S J V} {s : S} {j : J}

/-- Local data obtained by suppressing detachable fours. The reduced
graph may have new high-endpoint edges. An edge between chosen lows,
however, must already belong to the host. -/
structure Reduction (B : Board A I S J V) (G : SimpleGraph V) [DecidableRel G.Adj] (j : J) where
  C : Census V
  H : SimpleGraph V
  dec : DecidableRel H.Adj
  shape : C.Shape H
  group : V → I
  active : ∀ x ∈ C.high, B.active j (group x) x
  picks : ∀ x ∈ C.high, ∀ z ∈ C.pick x, B.Pick G (group x) x z
  original : ∀ z ∈ C.chosen, ∀ w ∈ C.chosen, H.Adj z w → G.Adj z w
  fixed : C.once ∪ C.twice ⊆ B.fixed
  endpoints : Finset V
  low : endpoints ⊆ C.low
  releasable : Disjoint endpoints B.fixed
  restore : endpoints = ∅ → C.vertices = B.vertices j
  extra : endpoints = ∅ → ∀ v ∈ C.vertices, ∀ w ∈ C.vertices,
    G.Adj v w → ¬ H.Adj v w → v ∈ C.low ∧ v ∉ B.fixed
  exchange : endpoints = ∅ → ∀ x ∈ C.high,
    ∃ (p : Walk G ((B.vertices j).erase x) (C.low \ B.fixed) x) (a : A) (t : S),
      B.group a = group x ∧ B.spare t a = x ∧
      ∀ v ∈ B.member t (B.group a), v ∉ B.fixed ∧ p.trial v x

namespace Reduction
variable (d : Reduction B G j)

omit [Fintype A] [DecidableEq I] in
theorem separated (atS : B.occurs s j) (sep : B.Separated G s) :
    d.C.Separate d.H := by
  intro x hx y hy ne z hz w hw
  obtain ⟨diff,out⟩ := sep atS (d.active x hx) (d.active y hy) ne
    (d.picks x hx z hz) (d.picks y hy w hw)
  exact ⟨diff,fun e => out (d.original z (mem_biUnion.mpr ⟨x,hx,hz⟩)
    w (mem_biUnion.mpr ⟨y,hy,hw⟩) e)⟩

omit [Fintype A] [DecidableEq I] in
theorem fixed_lows [Finite V] (atS : B.occurs s j) (sep : B.Separated G s) :
    d.C.low ⊆ B.fixed := by
  let : DecidableRel d.H.Adj := d.dec
  have cov := Census.all_covered d.shape (d.separated atS sep)
  intro z hz
  rcases mem_union.mp (cov hz) with m | m
  · rcases mem_union.mp m with c | c
    · obtain ⟨x,hx,hz⟩ := mem_biUnion.mp c
      exact (d.picks x hx z hz).1
    · exact d.fixed (mem_union_left _ c)
  · exact d.fixed (mem_union_right _ m)

include d
/-- With all lows fixed, no suppression is possible, so criticality
colours the old shore. The two choices consume two of the five places
of the departing high. -/
theorem impossible [Finite V] (rules : B.Rules G) (atS : B.occurs s j)
    (sep : B.Separated G s) : False := by
  classical
  let : DecidableRel d.H.Adj := d.dec
  have low := d.fixed_lows atS sep
  have clear : d.endpoints = ∅ := eq_empty_iff_forall_notMem.mpr fun _ hz =>
    Finset.disjoint_left.mp d.releasable hz (low (d.low hz))
  have induced : ∀ v ∈ d.C.vertices, ∀ w ∈ d.C.vertices, G.Adj v w → d.H.Adj v w := by
    intro v hv w hw e
    by_contra no
    obtain ⟨m,rel⟩ := d.extra clear v hv w hw e no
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
  obtain ⟨p,a,t,group,spare,trial⟩ := d.exchange clear x hx
  have missed : ∀ z ∈ d.C.pick x, p.Misses z := by
    intro z hz
    have pick := d.picks x hx z hz
    have qualify : B.Pick G (B.group a) (B.spare t a) z := by rwa [spare,group]
    obtain ⟨v,hv,no⟩ := Board.missing rules qualify
    exact ⟨v,x,(trial v hv).2,fun e => (trial v hv).1 (e ▸ pick.1),pick.2.2,no⟩
  obtain ⟨W,T,K,r,absent⟩ := p.stop missed
  have near : d.C.pick x ⊆ anchors G (d.C.vertices.erase x) x := by
    intro z hz
    have adj := (d.picks x hx z hz).2.2
    exact mem_anchors.mpr ⟨mem_erase.mpr ⟨adj.ne.symm,
      d.shape.lows (d.shape.targets (mem_biUnion.mpr ⟨x,hx,hz⟩))⟩,adj⟩
  rw [← d.restore clear] at r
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
