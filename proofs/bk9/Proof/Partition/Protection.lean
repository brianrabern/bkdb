import Partition.WingRows

/-! # A353 v2 V §2. Classification at a labelled high -/

namespace BK9.V3.Partition
open Finset

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {A K B H R P : Finset V} {i x w s : V} {p : Position V}

/-- An actual high, allowing any witness subgraph with that property. -/
def High (G : SimpleGraph V) (H : Finset V) (x : V) : Prop :=
  ∃ (J : SimpleGraph V) (W : Finset V), Witness G H J W ∧ x ∈ W ∧
    ∃ _d : DecidableRel J.Adj, 5 ≤ degIn J W x

omit [Fintype V] [DecidableRel G.Adj] in
theorem High.mem (h : High G H x) : x ∈ H := by
  obtain ⟨_,_,crit,hx,_⟩ := h
  exact crit.sub hx

theorem High.saves (h : High G H x) (m : Reverse.Minimum G) (a : Primary G H B) :
    cost G H = cost G (H.erase x) + 5 := by
  obtain ⟨J,W,crit,hx,d,high⟩ := h
  exact (crit.saturated a (m.degree_le _) hx high).1

theorem High.four (h : High G H x) (m : Reverse.Minimum G) (a : Primary G H B) :
    G.IsNClique 4 (anchors G B x) := (a.opposite (m.degree_le _) h.mem (h.saves m a)).2.1

/-- The active high lies on the first side. Use Position.flip for the other side. -/
structure Protected (G : SimpleGraph V) (p : Position V) (i x : V) (R : Finset V) : Prop where
  fill : Filled p.B p.H
  high : High G p.B x
  labelled : ∃ z, p.left i = some (R,z)
  xr : x ∈ R

omit [Fintype V] [DecidableRel G.Adj] in
theorem Protected.exists_completion (a : Protected G p i x R) (h : Well G p.B p.left) :
    ∃ w, Completes G R w := by
  obtain ⟨w,mem⟩ := a.labelled
  exact ⟨w,(h.label _ _ _ mem).record⟩

theorem Protected.opposite (a : Protected G p i x R) (h : Good G p)
    (wr : Completes G R w) : w ∈ anchors G p.H x := by
  obtain ⟨z,mem⟩ := a.labelled
  have label := h.left.label _ _ _ mem
  have wb := (a.fill w).resolve_left fun wh =>
    h.primary.left _ (insert_subset wh label.sub) (label.four.insert wr)
  exact mem_anchors.mpr ⟨wb,(wr _ a.xr).symm⟩

theorem Protected.paired (a : Protected G p i x R) (m : Reverse.Minimum G)
    (h : Good G p) (wr : Completes G R w) : Paired G R (anchors G p.H x) x w := by
  obtain ⟨z,mem⟩ := a.labelled
  have label := h.left.label _ _ _ mem
  exact ⟨label.four,a.high.four m h.primary,h.primary.disj.mono label.sub (filter_subset _ _),
    a.xr,a.opposite h wr,fun _ hv => (mem_anchors.mp hv).2,wr,label.nonlarge m a.xr⟩

theorem Protected.swap (a : Protected G p i x R) (m : Reverse.Minimum G)
    (h : Good G p) (wr : Completes G R w) : Swapped G p.B p.H R x w := by
  obtain ⟨J,W,crit,hx,d,high⟩ := a.high
  obtain ⟨z,mem⟩ := a.labelled
  exact crit.protected_swap h.primary a.fill m hx high (h.left.label _ _ _ mem) a.xr wr

def Sole (G : SimpleGraph V) (R : Finset V) (w : V) : Prop :=
  Completes G R w ∧ ∀ u, Completes G R u → u = w

/-- All alternatives before transfers have been excluded by nonrecurrence. -/
inductive Geometry (G : SimpleGraph V) (R P : Finset V) (x w : V) : Prop where
  | transfer (s : V) (d : Double G R P x w s) (sr : s ∈ R) : Geometry G R P x w
  | paired (only : Sole G R w) (one : Sole G P x) : Geometry G R P x w
  | two (s : V) (d : Double G P R w x s) (sp : s ∈ P) : Geometry G R P x w
  | edge (s : V) (d : Double G R P x w s) (sr : s ∉ R) (twins : Twins G x w) :
      Geometry G R P x w

theorem Protected.classify (a : Protected G p i x R) (m : Reverse.Minimum G)
    (h : Good G p) (wr : Completes G R w) : Geometry G R (anchors G p.H x) x w := by
  have pair := a.paired m h wr
  by_cases one : ∀ u, Completes G (anchors G p.H x) u → u = x
  · by_cases only : ∀ u, Completes G R u → u = w
    · exact .paired ⟨wr,only⟩ ⟨pair.xp,one⟩
    push Not at only
    obtain ⟨s,sr,ne⟩ := only
    exact .two s ⟨pair.flip m,sr,ne⟩ (a.opposite h sr)
  push Not at one
  obtain ⟨s,sp,ne⟩ := one
  have d : Double G R (anchors G p.H x) x w s := ⟨pair,sp,ne⟩
  by_cases sr : s ∈ R
  · exact .transfer s d sr
  exact .edge s d sr (d.twins m sr)

end BK9.V3.Partition
