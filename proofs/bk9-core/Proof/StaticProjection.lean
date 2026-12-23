import StaticCut

/-! # IX §3. Potential of the extracted critical subgraph -/

namespace BK9.V3.Static
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G H : SimpleGraph V}
variable [DecidableRel G.Adj] [DecidableRel H.Adj] {S X : Finset V}
variable {P : Finset (Finset V)} {u v : V}

/-- Old edges omitted inside X. Reversing G and H counts the new edges. -/
def removed (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] (X : Finset V) :=
  ((G.induce (↑X : Set V)).edgeFinset \ (H.induce (↑X : Set V)).edgeFinset).card

theorem removed_potential (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (X : Finset V) :
    potential H X = potential G X - 4 * (removed H G X : ℤ) + 4 * removed G H X := by
  let U := (G.induce (↑X : Set V)).edgeFinset
  let W := (H.induce (↑X : Set V)).edgeFinset
  have a := card_sdiff_add_card_inter U W
  have b := card_sdiff_add_card_inter W U
  rw [inter_comm W U] at b
  rw [potential_eq,potential_eq,removed,removed]
  unfold U W at *
  omega

theorem no_removed (zero : removed G H X = 0) (hu : u ∈ X) (hv : v ∈ X) (e : G.Adj u v) :
    H.Adj u v := by
  let a : (↑X : Set V) := ⟨u,hu⟩
  let b : (↑X : Set V) := ⟨v,hv⟩
  have le : (G.induce (↑X : Set V)).edgeFinset ⊆ (H.induce (↑X : Set V)).edgeFinset :=
    sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp zero)
  have old : s(a,b) ∈ (G.induce (↑X : Set V)).edgeFinset := by
    rw [mem_edgeFinset,mem_edgeSet,induce_adj]
    exact e
  have h := le old
  rw [mem_edgeFinset,mem_edgeSet,induce_adj] at h
  exact h

structure Projection (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (H : SimpleGraph V) (X : Finset V) : Prop where
  sub : X ⊂ S
  critical : CriticalOn H X
  ends : ∀ v ∈ X, ∀ u ∈ X, H.Adj v u → ¬ G.Adj v u → v ∈ highs G S

namespace Projection
variable (p : Projection G S H X)
include p

theorem low_star (hv : v ∈ X ∩ lowPart G 4 S) :
    anchors H X v = anchors G S v := by
  obtain ⟨vx,lo⟩ := mem_inter.mp hv
  have d : (anchors G S v).card = 4 := (mem_filter.mp lo).2
  apply eq_of_subset_of_card_le _ (d.le.trans (p.critical.min_degree vx))
  intro w hw
  obtain ⟨wx,e⟩ := mem_anchors.mp hw
  refine mem_anchors.mpr ⟨p.sub.1 wx,?_⟩
  by_contra no
  exact disjoint_left.mp StaticCore.high_low (p.ends v vx w wx e no) lo

omit [DecidableRel H.Adj] in
theorem closed : LowClosed G S X := by
  classical
  intro v hv w ws e
  have h : w ∈ anchors G S v := mem_anchors.mpr ⟨ws,e⟩
  rw [← p.low_star hv] at h
  exact (mem_anchors.mp h).1

omit [DecidableRel H.Adj] in
theorem size_lower (m : StaticCore G S P) : 4 ≤ cut G S X := by
  rw [cut,crossing_comm]
  exact m.critical.cut_sdiff p.sub p.critical.crit.nonempty

theorem potential_eq (m : StaticCore G S P) :
    potential H X = (localLows G S X : ℤ) - localHighs G S X +
      2 * cut G S X - 4 * removed H G X + 4 * removed G H X := by
  rw [removed_potential G H X,m.induced_potential p.sub.1]

theorem identity (m : StaticCore G S P) :
    3 * (cut G S X : ℤ) + internal G S P X + weight G S P X + 8 * removed G H X =
      2 * potential H X + 8 * removed H G X := by
  have := p.potential_eq m
  have := m.cut_balance p.sub.1 p.closed
  omega

variable [Finite V]

theorem one_bounds (m : StaticCore G S P) (one : removed H G X = 1) :
    4 ≤ cut G S X ∧ cut G S X ≤ 6 ∧ removed G H X = 0 ∧
      (¬ FiveOreOn H X → cut G S X = 4 ∧ internal G S P X = 0 ∧ weight G S P X = 0) := by
  have := p.size_lower m
  have := p.identity m
  have := p.critical.potential_le_five
  refine ⟨by omega,by omega,by omega,fun no => ?_⟩
  have := p.critical.non_ore_bound no
  omega

theorem two_bounds (m : StaticCore G S P) (two : removed H G X = 2) (big : 8 ≤ cut G S X) :
    FiveOreOn H X ∧ cut G S X = 8 ∧ internal G S P X + weight G S P X = 2 ∧
      removed G H X = 0 ∧ localHighs G S X = localLows G S X + 3 := by
  have := p.identity m
  have := p.potential_eq m
  have ore := p.critical.ore_of_three (by omega)
  have := ore.potential_five
  have eight : cut G S X = 8 := by omega
  have z : removed G H X = 0 := by omega
  exact ⟨ore,eight,by omega,z,by omega⟩

end Projection
end BK9.V3.Static
