import FixedSupport

/-! # A fixed vertex is at most one neighbour short in the whole sink -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition Relation
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t u : Sides V} {b : Bool}
    {K : Holds V} {D C A B : Finset V} {p : V → V} {z : V}

/-- Keep all the releases and the designated fixed vertices. -/
noncomputable def slice (G : SimpleGraph V) [DecidableRel G.Adj] (s : Sides V) (b : Bool) (D : Finset V) :=
  (s b \ fixed G s b) ∪ D

/-- The fixed vertices which have more neighbours at some reachable position. -/
noncomputable def holes (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : Sides V) (K : Holds V) (s : Sides V) (b : Bool) : Finset V := by
  classical
  exact (fixed G s b).filter fun v => ∃ t, ReflTransGen (P.Move G r K b) s t ∧
    degIn G (s b) v < degIn G (t b) v

omit [Fintype V] in
theorem Projection.top (a : Projection G s t b p)
    (zf : z ∈ fixed G s b) (seen : Seen G (s b) z) :
    degIn G (t b) z ≤ degIn G (s b) z := by
  classical
  have zs := (mem_filter.mp zf).1
  have zt := (mem_filter.mp (a.same.ge zf)).1
  apply card_le_card_of_injOn p _ (a.inj.mono (by exact_mod_cast filter_subset ..))
  intro i h
  obtain ⟨it,e⟩ := mem_anchors.mp h
  by_cases fix : i ∈ fixed G t b
  · have h' := (mem_filter.mp (a.same.le fix)).1
    exact mem_anchors.mpr ⟨a.maps i it,by rwa [a.pins i it h']⟩
  have edge := a.edge z zt (fun _ => seen) i it (fun k => (fix k).elim) e
  rw [a.pins _ zt zs] at edge
  exact mem_anchors.mpr ⟨a.maps i it,edge⟩

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) s)
    (path : ReflTransGen (P.Move G r K b) s t)
include m sel sink path

omit m sel in
theorem sink_again : Sink (P.Move G r K b) t :=
  fun _ h => (sink _ (path.trans h)).trans path

/-- At a fixed vertex in any witness the side degree is maximal over the sink. -/
theorem seen_top (zf : z ∈ fixed G s b) (seen : Seen G (s b) z) :
    degIn G (t b) z ≤ degIn G (s b) z := by
  obtain ⟨_,a⟩ := sink_projection m sel sink path
  exact a.top zf seen

/-- Each loss starts at a maximum, since only a high can leave. -/
theorem degree_step_bound (zf : z ∈ fixed G s b) :
    degIn G (s b) z ≤ degIn G (t b) z + 1 := by
  classical
  induction path with
  | refl => omega
  | @tail l k prev step ih =>
    obtain ⟨J,dec,W,x,w,d,rfl,next⟩ := step
    have zl := (fixed_eq m sel sink prev).ge zf
    have xs := d.witness.sub d.mem
    have le := degIn_mono (G := G) (show (l b).erase x ⊆ exchange l b x w b by
      simp only [exchange,↓reduceIte]; exact subset_insert ..) z
    have eq := K6Free.degIn_insert_of_notMem (G := G) (x := z) (notMem_erase x (l b))
    rw [insert_erase xs] at eq
    by_cases adj : G.Adj z x
    · have top := seen_top m sel (sink_again sink prev) (sink _ prev) zl
        ⟨J,W,d.witness,(d.all_contacts m (mem_filter.mp zl).1 adj.symm).1⟩
      simp [adj] at eq
      omega
    simp [adj] at eq
    omega

/-- Degree plus the missing unit does not vary. -/
theorem degree_plus_hole (zf : z ∈ fixed G s b) :
    degIn G (s b) z + (if z ∈ P.holes G r K s b then 1 else 0) =
      degIn G (t b) z + (if z ∈ P.holes G r K t b then 1 else 0) := by
  classical
  have zt := (fixed_eq m sel sink path).ge zf
  have term := sink_again sink path
  have lo := degree_step_bound m sel sink path zf
  have hi := degree_step_bound m sel term (sink _ path) zt
  unfold holes
  simp only [mem_filter,zf,zt,true_and]
  split_ifs with a c c
  · obtain ⟨u,hu,more⟩ := a
    obtain ⟨v,hv,also⟩ := c
    have := degree_step_bound m sel (sink_again sink hu) ((sink _ hu).trans path)
      ((fixed_eq m sel sink hu).ge zf)
    have := degree_step_bound m sel (sink_again term hv) ((term _ hv).trans (sink _ path))
      ((fixed_eq m sel term hv).ge zt)
    omega
  · obtain ⟨u,h,k⟩ := a
    have le : degIn G (u b) z ≤ degIn G (t b) z :=
      le_of_not_gt fun lt => c ⟨u,(sink _ path).trans h,lt⟩
    omega
  · obtain ⟨u,h,k⟩ := c
    have le : degIn G (u b) z ≤ degIn G (s b) z :=
      le_of_not_gt fun lt => a ⟨u,path.trans h,lt⟩
    omega
  · exact congrArg (· + 0) (le_antisymm
      (le_of_not_gt fun lt => c ⟨s,sink _ path,lt⟩)
      (le_of_not_gt fun lt => a ⟨t,path,lt⟩))

#print axioms degree_plus_hole
end ThreeEdges.Support.Policy
