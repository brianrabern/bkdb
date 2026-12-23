import Partition.Overlap

/-! # A353 v2 IV §2. At two equality rows every remaining exit is a bridge -/

namespace BK9.V3.Partition

open Finset

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {B H L Q A R : Finset V} {x y : V} {e f : V × V}

/-- The edge e is the only edge crossing a cut of the given side. -/
def OnlyExit (G : SimpleGraph V) (L : Finset V) (e : V × V) : Prop :=
  ∃ T ⊆ L, e.1 ∉ T ∧ e.2 ∈ T ∧
    ∀ u ∈ L, u ∉ T → ∀ v ∈ T, G.Adj u v → (u,v) = e

theorem exit_of_closed (d : Disjoint R A) (he : e ∈ links G A R)
    (sub : B ⊆ A) (closed : Closed G A B) (hit : e.2 ∈ B)
    (only : ∀ f ∈ links G A R, f.2 ∈ B → f = e) : OnlyExit G (R ∪ A) e := by
  refine ⟨B, sub.trans subset_union_right, ?_, hit, ?_⟩
  · exact fun h => disjoint_left.mp d (mem_links.mp he).1.1 (sub h)
  intro u hu miss v hv adj
  rcases mem_union.mp hu with ur | ua
  · exact only (u,v) (mem_links.mpr ⟨⟨ur, sub hv⟩, adj⟩) hv
  exact (miss (closed _ hv _ ua adj.symm)).elim


theorem single_exit (d : Disjoint R A) (he : e ∈ links G A R)
    (plain : Single G A (links G A R) e) : OnlyExit G (R ∪ A) e := by
  obtain ⟨C, c, mem, only⟩ := plain
  obtain ⟨sub, _, closed⟩ := mem_counted.mp c
  exact exit_of_closed d he sub closed mem only


variable [Fintype V]


end BK9.V3.Partition
