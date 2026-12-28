import Motion

/-! # One-edge attachments are the only obstruction to closure -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {x y w z : V} {R Q D E : Finset V}
open BK9.V3
variable {J : SimpleGraph V} [DecidableRel J.Adj] {W X Y C T : Finset V}
    {K : Holds V} {u v : V}


/-- The tree is a component after deleting v. Its only contact with v
is z. We only need attachments at fixed vertices. -/
def Pendant (G : SimpleGraph V) [DecidableRel G.Adj] (s : Sides V)
    (b : Bool) (v z : V) :=
  v ∈ fixed G s b ∧ G.Adj v z ∧ ∃ C ∈ counted G ((s b).erase v),
    z ∈ C ∧ ∀ u ∈ C, G.Adj v u → u = z

theorem pendant_of_missed (m : Reverse.Minimum G) (c : Complete G s)
    (j : Witness G (s b) J W) (vw : v ∈ W) (f : v ∈ fixed G s b)
    (zs : z ∈ s b) (e : G.Adj v z) (out : z ∉ W) : Pendant G s b v z := by
  classical
  have p := (c b).1
  refine ⟨f,e,?_⟩
  by_contra no
  have sub : insert z (anchors J W v) ⊆ anchors G ((s b).erase v) v := by
    refine insert_subset (mem_anchors.mpr ⟨mem_erase.mpr ⟨e.ne.symm,zs⟩,e⟩) ?_
    intro u h
    obtain ⟨uw,a⟩ := mem_anchors.mp h
    exact mem_anchors.mpr ⟨mem_erase.mpr ⟨a.ne.symm,j.sub uw⟩,j.edges a⟩
  have gain := paid (notMem_erase v (s b)) sub (by
    intro C h
    have hc := (mem_sdiff.mp h).1
    have extra : ∃ u ∈ C, G.Adj v u ∧ u ≠ z := by
      by_contra! only
      obtain ⟨u,hu,a⟩ := lost_touches h
      exact no ⟨C,hc,only u hu a ▸ hu,only⟩
    obtain ⟨u,hu,a,ne⟩ := extra
    refine ⟨u,hu,a,fun k => ?_⟩
    exact Finset.disjoint_left.mp (j.remainder p (m.degree_le _) vw hc) hu
      (anchors_subset_erase J W v ((mem_insert.mp k).resolve_left ne)))
  rw [insert_erase (j.sub vw),card_insert_of_notMem (fun k => out (mem_anchors.mp k).1)] at gain
  have lo := j.critical.min_degree vw
  unfold degIn at lo
  exact (mem_filter.mp f).2 ⟨j.sub vw,le_antisymm (p.saving (j.sub vw)) (by omega)⟩

/-- A fixed triangle meets a witness in all or none of its vertices.
A missed vertex and the third vertex would give two contacts. -/
theorem fixed_triangle (m : Reverse.Minimum G) (c : Complete G s)
    (j : Witness G (s b) J W) (tri : G.IsNClique 3 T) (f : T ⊆ fixed G s b)
    (vt : v ∈ T) (zt : z ∈ T) (vw : v ∈ W) : z ∈ W := by
  classical
  by_contra out
  have ne : v ≠ z := fun e => out (e ▸ vw)
  obtain ⟨_,_,C,hc,zc,only⟩ := pendant_of_missed m c j vw (f vt)
    (mem_filter.mp (f zt)).1 (tri.1 vt zt ne) out
  have sub : T ⊆ {v,z} := by
    intro u ut
    by_cases uv : u = v
    · simp [uv]
    by_cases uz : u = z
    · simp [uz]
    have uc := (mem_counted.mp hc).2.2 z zc u
      (mem_erase.mpr ⟨uv,(mem_filter.mp (f ut)).1⟩) (tri.1 zt ut (Ne.symm uz))
    exact (uz (only u uc (tri.1 vt ut (Ne.symm uv)))).elim
  have le := card_le_card sub
  rw [tri.2,card_pair ne] at le
  omega

#print axioms fixed_triangle
end ThreeEdges.Support.Policy
