import HistoriesCap
import Partition.MobileIndex

/-! VIII §2. New and missing external contacts on the actual two states.
A vertex on H both times keeps every surviving cyclic contact. -/

namespace BK9.V3.Histories
open Finset Relation BK9.V3.Partition

variable {V : Type} [DecidableEq V] [Fintype V] {G M : SimpleGraph V}
  [DecidableRel G.Adj] {D I J W N : Finset V} {p : Position V}
  {L K : Lift V} {u v y : V}

structure External (G : SimpleGraph V) [DecidableRel G.Adj] (p : Position V)
    (D : Finset V) (L K : Lift V) (v u : V) : Prop where
  old : u ∈ L.state.B
  now : u ∈ K.state.H
  edge : G.Adj v u
  node : ∃ I, Changing G p D K I ∧ u ∈ actualRows G p D K I ∧ ¬ Completes G (K.rows I) v

structure Missing (G : SimpleGraph V) [DecidableRel G.Adj] (p : Position V)
    (D : Finset V) (L K : Lift V) (v y : V) : Prop where
  old : y ∈ L.state.H
  now : y ∈ K.state.B
  cyclic : Cyclic G L.state.H v y
  node : ∃ I, Changing G p D K I ∧ y ∈ K.rows I ∧ ¬ Completes G (K.rows I) v

theorem Missing.edge (h : Missing G p D L K v y) : G.Adj v y :=
  (mem_anchors.mp h.cyclic.2.1).2

theorem Missing.partial (h : Missing G p D L K v y) (m : Reverse.Minimum G)
    (g : BK9.V3.Partition.Stage G p D K) : PartialContact G K.state.B v y := by
  obtain ⟨I,c,row,no⟩ := h.node
  have f := c.index m g
  refine ⟨h.now,h.edge,⟨_,f.sub,f.four,row⟩,?_⟩
  intro R sub four yr
  rw [← c.nonoverlap m sub four (not_disjoint_iff.mpr ⟨y,row,yr⟩)]
  exact no

theorem Missing.four (h : Missing G p D L K v y) (m : Reverse.Minimum G)
    (g : BK9.V3.Partition.Stage G p D K) (w : Witness G (K.state.H \ D) M W) (hv : v ∈ W) :
    (cyclicRows G K.state.H v).card = 4 :=
  partial_four m (g.tied.stable m).primary.flip (w.enlarge sdiff_subset) hv (h.partial m g)

theorem External.origin (e : External G p D L K v u) (m : Reverse.Minimum G)
    (g : BK9.V3.Partition.Stage G p D L) (path : ReflTransGen (Transit G p D) L K)
    (vh : v ∈ K.state.H) : v ∈ L.state.H := by
  obtain ⟨I,c,row,no⟩ := e.node
  have t := g.reached m path
  have f := c.index m t
  have ref := (f.walk m (g.terminal _ path)).1
  rw [← g.actualRows_eq path I] at row
  have here := g.occupant m ref row e.old
  apply (g.tied.filled _).resolve_left
  intro vb
  have old := g.mobile_full m ref here ⟨_,path,e.now⟩ vb e.edge.symm
  have mem : v ∈ actualRows G p D K I := actualRows_in (g.terminal _ path) I old
  exact no ((f.support m mem).resolve_left (fun h =>
    disjoint_right.mp (t.tied.stable m).primary.disj vh (f.sub h)))

theorem persists_H (m : Reverse.Minimum G) (g : BK9.V3.Partition.Stage G p D L)
    (path : ReflTransGen (Transit G p D) L K) (vh : v ∈ K.state.H) (uh : u ∈ K.state.H)
    (edge : G.Adj v u) (old : v ∈ L.state.H → u ∈ L.state.H → Cyclic G L.state.H v u) :
    Cyclic G K.state.H v u := by
  simpa using (cyclic_path m g path (empty_subset D) (a := v) (b := u)
    (by simpa) (by simpa) edge (by simpa))

theorem new_cyclic (m : Reverse.Minimum G) (g : BK9.V3.Partition.Stage G p D L)
    (path : ReflTransGen (Transit G p D) L K) (vh : v ∈ K.state.H)
    (ub : u ∈ L.state.B) (uh : u ∈ K.state.H) (edge : G.Adj v u) :
    u ∈ cyclicRows G K.state.H v \ cyclicRows G L.state.H v := by
  have out := disjoint_left.mp (g.tied.stable m).primary.disj ub
  exact mem_sdiff.mpr ⟨mem_cyclicRows.mpr (persists_H m g path vh uh edge
    (fun _ h => (out h).elim)),fun h => out (mem_anchors.mp (cyclic_sub h)).1⟩

/-- A lost cyclic contact has moved to the current B side, where it lies
on an actual changing index. -/
theorem lost_index (m : Reverse.Minimum G) (g : BK9.V3.Partition.Stage G p D L)
    (path : ReflTransGen (Transit G p D) L K) (vh : v ∈ K.state.H)
    (lost : u ∈ cyclicRows G L.state.H v \ cyclicRows G K.state.H v) :
    u ∈ K.state.B ∧ ∃ I, Changing G p D K I ∧ u ∈ K.rows I := by
  obtain ⟨old,out⟩ := mem_sdiff.mp lost
  obtain ⟨oh,edge⟩ := mem_anchors.mp (cyclic_sub old)
  have t := g.reached m path
  have ub := (t.tied.filled u).resolve_right fun uh => out (mem_cyclicRows.mpr
    (persists_H m g path vh uh edge (fun _ _ => mem_cyclicRows.mp old)))
  exact ⟨ub,t.mobile_index m ub ⟨L,g.terminal _ path,oh⟩⟩

/-- At a completed index, the B positions replaced since the reference
become cyclic contacts on H. -/
theorem completed_shift (m : Reverse.Minimum G) (g : BK9.V3.Partition.Stage G p D L)
    (path : ReflTransGen (Transit G p D) L K) (old : v ∈ L.state.H) (vh : v ∈ K.state.H)
    (c : Changing G p D K I) (full : Completes G (K.rows I) v)
    (hu : u ∈ L.rows I \ K.rows I) :
    u ∈ cyclicRows G K.state.H v \ cyclicRows G L.state.H v := by
  have t := g.reached m path
  have f := c.index m t
  have ref := (f.walk m (g.terminal _ path)).1
  have hit : v ∈ support G (L.rows I) := by
    rw [← g.support_eq m ref path]
    exact .inr full
  have oldFull := hit.resolve_left (fun row =>
    disjoint_right.mp (g.tied.stable m).primary.disj old (ref.sub row))
  obtain ⟨row,out⟩ := mem_sdiff.mp hu
  have uh := (t.tied.filled u).resolve_left fun ub =>
    out (t.occupant m f (actualRows_in (g.terminal _ path) I row) ub)
  exact new_cyclic m g path vh (ref.sub row) uh (oldFull _ row)

end BK9.V3.Histories
