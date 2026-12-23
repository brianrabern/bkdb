import Partition.MissingTest

/-! # A353 v2 VIII §3. Two missing contacts force a declaration -/

namespace BK9.V3.Partition
open Finset Relation

variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] {p : Position V} {D I W : Finset V}
  {l k : Lift V} {x y v : V}

theorem FourIndex.one_original (f : FourIndex G k I) (m : Reverse.Minimum G)
    (g : Stage G p D l) (path : ReflTransGen (Transit G p D) l k)
    (size : (actualRows G p D k I).card ≤ 5)
    (xh : x ∈ l.state.H) (yh : y ∈ l.state.H)
    (xi : x ∈ k.rows I) (yi : y ∈ k.rows I) : x = y := by
  by_contra ne
  have walk := g.terminal _ path
  have old := (f.walk m walk).1
  have dis : Disjoint (l.rows I) ({x,y} : Finset V) :=
    (g.tied.stable m).primary.disj.mono old.sub
      (insert_subset xh (singleton_subset_iff.mpr yh))
  have inc : l.rows I ∪ {x,y} ⊆ actualRows G p D k I :=
    union_subset (actualRows_in walk I) ((insert_subset xi (singleton_subset_iff.mpr yi)).trans
      (actualRows_in .refl I))
  have bound := (card_le_card inc).trans size
  rw [card_union_of_disjoint dis,old.four.card_eq,card_pair ne] at bound
  omega

variable [DecidableRel J.Adj]

theorem Joint.missing_test (j : Joint G p D l k) (m : Reverse.Minimum G)
    (w : Witness G (k.state.H \ D) J W) (hv : v ∈ W)
    (small : ¬ Large G v) (off : Off k.state.right v)
    (old : x ∈ l.state.H) (edge : G.Adj v x)
    (c : Changing G p D k I) (row : x ∈ k.rows I) (no : ¬ Completes G (k.rows I) v)
    (diff : x ≠ y) (other : PartialContact G k.state.B v y) :
    Histories.Test G p D k I v ∧ (actualRows G p D k I).card ≤ 5 := by
  have part := c.partial_contact m j.stage row edge no
  have unc := w.node_uncounted m j.stage hv off part other diff row
  exact j.base.missing_test m j.path old c row unc (mem_sdiff.mp (w.sub hv)).1 small off
    (w.two_incomplete m j.stage.tied hv part other diff) edge

theorem Joint.two_missing (j : Joint G p D l k) (m : Reverse.Minimum G)
    (w : Witness G (k.state.H \ D) J W) (hv : v ∈ W)
    (small : ¬ Large G v) (off : Off k.state.right v)
    (diff : x ≠ y) (xh : x ∈ l.state.H) (yh : y ∈ l.state.H)
    (ex : G.Adj v x) (ey : G.Adj v y)
    (a : ∃ I, Changing G p D k I ∧ x ∈ k.rows I ∧ ¬ Completes G (k.rows I) v)
    (b : ∃ I, Changing G p D k I ∧ y ∈ k.rows I ∧ ¬ Completes G (k.rows I) v) : False := by
  obtain ⟨I,c,row,no⟩ := a
  obtain ⟨K,d,hit,miss⟩ := b
  obtain ⟨first,size⟩ := j.missing_test m w hv small off xh ex c row no diff
    (d.partial_contact m j.stage hit ey miss)
  obtain ⟨second,_⟩ := j.missing_test m w hv small off yh ey d hit miss diff.symm
    (c.partial_contact m j.stage row ex no)
  have same := (j.all _ j.path).unique w hv small off first second
  subst K
  exact diff ((c.index m j.stage).one_original m j.base j.path size xh yh row hit)

end BK9.V3.Partition
