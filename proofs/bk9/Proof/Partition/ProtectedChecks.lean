import Partition.ProtectedReturn

/-! # A353 v2 XV §§5.2–5.3. The label triangle at a later state -/

namespace BK9.V3.Partition.MovingSystem
open Finset Slots Static HighLabels

variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj] {W T : Finset V}
  {P : Finset (Finset V)} {p a u i z y : V}
  (A : MovingSystem G) {s t : A.State} {n : A.Node}

theorem protected_tip (o : A.occurs s J W P) (label : insert p T ∈ P)
    (hi : HighAt J W p) :
    ∃ i z, s.val.state.right i = some (insert p T,z) ∧
      Protected G s.val.state.flip i p (insert p T) := by
  obtain ⟨i,z,lab⟩ := A.label_book o label s
  exact ⟨i,z,lab,(A.at_state s).stage.tied.filled.flip,
    ⟨J,W,(A.witness o).enlarge sdiff_subset,hi.1,_,hi.2.ge⟩,⟨z,lab⟩,mem_insert_self ..⟩

theorem protected_misses (o : A.occurs s J W P) (label : insert p T ∈ P)
    (tri : LowTriangle J W T p y) (hi : HighAt J W p)
    (occ : a ∈ A.pool n ∩ A.H s) (pa : G.Adj p a)
    (ut : u ∈ T) : ¬ G.Adj a u := by
  obtain ⟨i,z,lab,act⟩ := A.protected_tip o label hi
  have g := (A.at_state s).stage.tied.stable A.min
  have w := (A.witness o).enlarge (show A.H s \ A.D ⊆ A.H s from sdiff_subset)
  have sat := (w.saturated g.primary.flip (A.min.degree_le p) hi.1 hi.2.ge).2.2.1
  have aw : a ∈ W := (mem_anchors.mp (show a ∈ anchors J W p by
    rw [sat]; exact mem_anchors.mpr ⟨(mem_inter.mp occ).2,pa⟩)).1
  have absent : a ∉ insert p T :=
    disjoint_left.mp (A.label_avoids o label n).symm (A.pool_carrier n (mem_inter.mp occ).1)
  have ay : a ≠ y := fun h => (A.family.apart
    (show A.family.pair s p y from ⟨J,_,W,P,T,o,tri⟩)).2 (h ▸ pa)
  have miss : ¬ J.Adj u a := by
    intro adj
    have hit := mem_anchors.mpr (show a ∈ W ∧ J.Adj u a from ⟨aw,adj⟩)
    rw [tri.neighbors ut] at hit
    exact absent (mem_insert.mpr ((mem_insert.mp (mem_erase.mp hit).2).imp_right
      fun h => (mem_insert.mp h).resolve_left ay))
  intro edge
  have gain := (w.omitted g.primary.flip (A.min.degree_le _)
    (mem_filter.mp (tri.low ut)).1 aw edge.symm miss).2.2.1
  exact act.mate_no_save A.min g (mem_insert_of_mem ut)
    (fun h => tri.x_out (h ▸ ut)) gain

theorem protected_unchanged (o : A.occurs s J W P) (label : insert p T ∈ P)
    (hi : HighAt J W p) (occ : a ∈ A.pool n ∩ A.H s) (pa : G.Adj p a)
    (atH : a ∈ A.H t) : anchors G (A.H t) p ⊆ anchors G (A.H s) p := by
  obtain ⟨i,z,lab,act⟩ := A.protected_tip o label hi
  have sub := A.protected_four act lab occ pa atH
  intro v hv
  obtain ⟨vh,e⟩ := mem_anchors.mp hv
  refine mem_anchors.mpr ⟨((A.at_state s).stage.tied.filled v).resolve_left ?_,e⟩
  intro vb
  exact disjoint_left.mp ((A.at_state t).stage.tied.stable A.min).primary.disj
    (sub (mem_anchors.mpr ⟨vb,e⟩)) vh

theorem protected_spare (o : A.occurs s J W P) (label : insert p T ∈ P)
    (tri : LowTriangle J W T p y) (hi : HighAt J W p)
    (occ : a ∈ A.pool n ∩ A.H s) (pa : G.Adj p a)
    (atH : a ∈ A.H t) (ut : u ∈ T) : ¬ GainFive G (A.H t) u := by
  obtain ⟨i,z,lab,act⟩ := A.protected_tip o label hi
  have sub := A.protected_four act lab occ pa atH
  have g := (A.at_state s).stage.tied.stable A.min
  have h := (A.at_state t).stage.tied.stable A.min
  have four := act.high.four A.min g.primary.flip
  have lab' : t.val.state.right i = some (insert p T,z) := by rw [A.right,← A.right s]; exact lab
  have recd := h.right.label _ _ _ lab'
  have hit := act.opposite g.flip.toGood (g.right.label _ _ _ lab).record
  have ur : u ∈ insert p T := mem_insert_of_mem ut
  intro gain
  have eq := h.primary.flip.opp_coincide A.min.degree_le (recd.sub ur)
    gain sub four hit (recd.record _ ur).symm
  have comp : Completes G (anchors G s.val.state.B p) u := by
    rw [eq]
    exact fun _ hv => (mem_anchors.mp hv).2
  rcases A.protected_choices act lab occ pa comp with up|ua
  · exact tri.x_out (up ▸ ut)
  exact disjoint_left.mp (A.label_avoids o label n) ur
    (ua.symm ▸ A.pool_carrier n (mem_inter.mp occ).1)

end BK9.V3.Partition.MovingSystem
