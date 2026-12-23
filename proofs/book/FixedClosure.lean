import Pendant

/-! # A single closed fixed set for the entire sink -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {x y w z : V} {R Q D E : Finset V}
open BK9.V3
variable {J : SimpleGraph V} [DecidableRel J.Adj] {W X Y C T : Finset V}
    {K : Holds V} {u v : V}


open Relation
variable {t : Sides V}

noncomputable def boardFixed (G : SimpleGraph V) [DecidableRel G.Adj] (s : Sides V)
    (b : Bool) : Finset V := by
  classical
  exact (fixed G s b).filter fun z => ∀ v, ¬ Pendant G s b v z

theorem boardFixed_sub : boardFixed G s b ⊆ fixed G s b := by
  classical
  exact filter_subset ..

theorem boardFixed_mem (m : Reverse.Minimum G) (c : Complete G s)
    (j : Witness G (s b) J W) (zw : z ∈ W) (f : z ∈ fixed G s b) :
    z ∈ boardFixed G s b := by
  classical
  exact mem_filter.mpr ⟨f,fun _ h => h.absent m c j zw⟩

theorem boardFixed_closed (m : Reverse.Minimum G) (c : Complete G s)
    (j : Witness G (s b) J W) (vw : v ∈ W) (vf : v ∈ fixed G s b)
    (zf : z ∈ boardFixed G s b) (e : G.Adj v z) : z ∈ W := by
  classical
  by_contra out
  exact (mem_filter.mp zf).2 v (pendant_of_missed m c j vw vf
    (mem_filter.mp (boardFixed_sub zf)).1 e out)

theorem Pendant.pull (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (path : ReflTransGen (P.Move G r K b) s t) (h : Pendant G t b v z) : Pendant G s b v z := by
  induction path with
  | refl => exact h
  | tail _ move ih => exact ih (Pendant.before m sel move h)

/-- Both fixedness and single-contact attachments pull back. Use the
return path for the converse. -/
theorem boardFixed_eq (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) s)
    (path : ReflTransGen (P.Move G r K b) s t) :
    boardFixed G t b = boardFixed G s b := by
  classical
  have back := sink _ path
  ext z
  simp only [boardFixed,mem_filter,fixed_eq m sel sink path]
  exact and_congr_right fun _ => ⟨fun h v a => h v (Pendant.pull m sel back a),
    fun h v a => h v (Pendant.pull m sel path a)⟩

/-- A row member in a witness can have at most one side neighbour
outside it. This bound also works before trimming the fixed set. -/
theorem boundary_unique (m : Reverse.Minimum G) (c : Complete G s)
    (j : Witness G (s b) J W) (vw : v ∈ W) (rv : Release G (s b) v)
    (xw : x ∈ s b) (vx : G.Adj v x) (out : x ∉ W)
    (zw : z ∈ s b) (vz : G.Adj v z) (far : z ∉ W) : x = z := by
  have sub : anchors G W v ⊆ anchors G (s b) v := filter_subset_filter _ j.sub
  have size := ((c b).1.opposite (m.degree_le _) rv.1 rv.2).1
  have lo := j.lower vw
  unfold degIn at size lo
  have le : (anchors G (s b) v \ anchors G W v).card ≤ 1 := by
    rw [card_sdiff_of_subset sub]
    omega
  exact card_le_one.mp le x
    (mem_sdiff.mpr ⟨mem_anchors.mpr ⟨xw,vx⟩,fun h => out (mem_anchors.mp h).1⟩) z
    (mem_sdiff.mpr ⟨mem_anchors.mpr ⟨zw,vz⟩,fun h => far (mem_anchors.mp h).1⟩)

#print axioms boardFixed_closed
#print axioms boardFixed_eq
#print axioms boundary_unique
end ThreeEdges.Support.Policy
