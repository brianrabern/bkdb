import HistoriesLimit
import Partition.JointRules

/-! XIII §2. A reference-B contact is cyclic even in the reduced side.
A fifth such contact may be a missing witness edge on the same support. -/
namespace BK9.V3.Histories
open Finset Relation BK9.V3.Partition

variable {V : Type} [DecidableEq V] [Fintype V] {G M : SimpleGraph V}
  [DecidableRel G.Adj] {p : Position V} {D W I : Finset V}
  {L K T : Lift V} {u v x : V}

theorem reference_clean (m : Reverse.Minimum G) (j : Joint G p D L K)
    (b : x ∈ L.state.B) : x ∉ D :=
  fun h => disjoint_left.mp (j.base.tied.stable m).primary.disj b (j.base.declared.sub h)

theorem new_reduced (m : Reverse.Minimum G) (j : Joint G p D L K)
    (vv : v ∈ K.state.H \ D) (b : x ∈ L.state.B) (h : x ∈ K.state.H)
    (e : G.Adj v x) : Cyclic G (K.state.H \ D) v x :=
  cyclic_path m j.base j.path (Subset.refl D) vv (mem_sdiff.mpr ⟨h,reference_clean m j b⟩)
    e fun _ prior => (disjoint_left.mp (j.base.tied.stable m).primary.disj b
      (mem_sdiff.mp prior).1).elim

theorem reference_full (m : Reverse.Minimum G) (j : Joint G p D L K)
    (f : FourIndex G L I) (old : v ∈ L.state.H) (hit : v ∈ support G (K.rows I)) :
    Completes G (L.rows I) v := by
  rw [j.base.support_eq m f j.path] at hit
  exact hit.resolve_left fun h => disjoint_right.mp (j.base.tied.stable m).primary.disj old (f.sub h)

theorem now_full (m : Reverse.Minimum G) (j : Joint G p D L K)
    (f : FourIndex G L I) (now : v ∈ K.state.H) (hit : v ∈ support G (L.rows I)) :
    Completes G (K.rows I) v := by
  rw [← j.base.support_eq m f j.path] at hit
  exact hit.resolve_left fun h => disjoint_right.mp (j.stage.tied.stable m).primary.disj now
    ((f.walk m j.path).1.sub h)

theorem entered_full (m : Reverse.Minimum G) (j : Joint G p D L K)
    (f : FourIndex G L I) (xrow : x ∈ L.rows I) (now : x ∈ K.state.H) :
    Completes G (K.rows I) x := now_full m j f now (.inl xrow)

theorem gain_index (m : Reverse.Minimum G) (j : Joint G p D L K)
    (f : FourIndex G L I) (now : v ∈ K.state.H)
    (gain : cost G K.state.H = cost G (K.state.H.erase v) + 5)
    (full : Completes G (K.rows I) v) : K.rows I = anchors G K.state.B v := by
  have cur := (f.walk m j.path).1
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (K.rows I).card by rw [cur.four.card_eq]; decide)
  exact (j.stage.tied.stable m).primary.flip.opp_coincide m.degree_le now gain cur.sub cur.four
    hx (full _ hx)

variable [DecidableRel M.Adj]

theorem new_gain (m : Reverse.Minimum G) (j : Joint G p D L K)
    (w : Witness G (K.state.H \ D) M W) (hv : v ∈ W)
    (b : x ∈ L.state.B) (h : x ∈ K.state.H) (e : G.Adj v x) (fresh : x ∉ anchors M W v) :
    Cyclic G (K.state.H \ D) v x ∧
    cost G K.state.H = cost G (K.state.H.erase v) + 5 := by
  have full := w.enlarge (show K.state.H \ D ⊆ K.state.H from sdiff_subset)
  have r := new_cyclic m j.base j.path (full.sub hv) b h e
  have sub : insert x (anchors M W v) ⊆ cyclicRows G K.state.H v :=
    insert_subset (mem_sdiff.mp r).1 ((full.anchors_le _).trans (witness_cycles full hv))
  have bound := card_le_card sub
  rw [card_insert_of_notMem fresh] at bound
  have lo : 4 ≤ (anchors M W v).card := w.critical.min_degree hv
  exact ⟨new_reduced m j (w.sub hv) b h e,
    (cyclic_five m (j.stage.tied.stable m).primary.flip full hv (by omega)).1⟩

theorem reentry_gain (m : Reverse.Minimum G) (j : Joint G p D L K)
    (w : Witness G (K.state.H \ D) M W) (hv : v ∈ W)
    (f : FourIndex G L I) (old : v ∈ L.state.H) (hit : v ∈ support G (L.rows I))
    (row : x ∈ L.rows I) (now : x ∈ K.state.H) (fresh : x ∉ anchors M W v) :
    Cyclic G (K.state.H \ D) v x ∧
    cost G K.state.H = cost G (K.state.H.erase v) + 5 := by
  have full := hit.resolve_left fun h => disjoint_right.mp (j.base.tied.stable m).primary.disj old
    (f.sub h)
  exact new_gain m j w hv (f.sub row) now (full _ row) fresh

end BK9.V3.Histories
