import Partition.SparseTips
import CriticalDensity
import PairDegrees

/-! # A353 v2 V §3. Two independent low tips leave an uncounted remainder -/

namespace BK9.V3.Partition
open Finset

variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj] {H W C S : Finset V} {a b : V}

/-- Deleting both degree-four rows raises the potential by at most fourteen. -/
theorem Witness.low_tips (w : Witness G H J W) (free : Free G H)
    (ha : a ∈ W) (hb : b ∈ W) (diff : a ≠ b) (miss : ¬ G.Adj a b)
    (da : degIn J W a = 4) (db : degIn J W b = 4) (tree : Tree G C) :
    ¬ W \ {a,b} ⊆ C := by
  intro sub
  have pair : ({a,b} : Finset V) ⊆ W := insert_subset ha (singleton_subset_iff.mpr hb)
  have size : 4 ≤ (W \ {a,b}).card := by
    rw [card_sdiff_of_subset pair,card_pair diff]
    have := w.large free
    omega
  have join : ∀ u, degIn G (W \ {a,b}) u + degIn G {a,b} u = degIn G W u := by
    intro u
    rw [← degIn_union sdiff_disjoint, sdiff_union_of_subset pair]
  have low (u : V) (hu : u ∈ W \ {a,b}) : 2 ≤ degIn G (W \ {a,b}) u := by
    have := w.lower (mem_sdiff.mp hu).1
    have cap : degIn G {a,b} u ≤ ({a,b} : Finset V).card := card_le_card (filter_subset _ _)
    rw [card_pair diff] at cap
    have := join u
    omega
  have le : potential J (W \ {a,b}) ≤ 19 := by
    rw [sdiff_insert,sdiff_singleton_eq_erase,potential_erase J (mem_erase.mpr ⟨diff,ha⟩),
      potential_erase J hb]
    have := w.critical.potential_le_five
    have := degIn_mono (G := J) (erase_subset b W) a
    omega
  have dense := (potential_mono_edges (W \ {a,b}) (G := J) (H := G)
    (fun _ _ _ _ e => w.edges e)).trans le
  rw [potential_degreeSum] at dense
  change 9 * _ - 2 * (incidences G (W \ {a,b}) : ℤ) ≤ 19 at dense
  have four := tree.dense_tips sub size low (by omega)
  have none : degIn G {a,b} a = 0 := by simp [degIn,anchors,filter_insert,filter_singleton,miss]
  have hi := w.lower ha
  have := join a
  have full : W \ {a,b} = anchors G (W \ {a,b}) a :=
    (eq_of_subset_of_card_le (filter_subset _ _) (show (W \ {a,b}).card ≤ degIn G (W \ {a,b}) a by
      rw [four.card_eq]; omega)).symm
  apply free _ (insert_subset (w.sub ha) (sdiff_subset.trans w.sub))
  exact four.insert fun _ hv => (mem_anchors.mp (full ▸ hv)).2

omit [Fintype V] [DecidableRel G.Adj] in
theorem Witness.tips_connected (w : Witness G H J W)
    (ha : a ∈ W) (hb : b ∈ W) (diff : a ≠ b)
    (ca : degIn J W a ≤ 5) (cb : degIn J W b ≤ 5)
    (low : degIn J W a + degIn J W b ≤ 9) :
    ConnOn J (W \ {a,b}) := by
  rw [sdiff_insert,sdiff_singleton_eq_erase]
  by_contra bad
  obtain ⟨_,eq,eq'⟩ := w.critical.separator_high hb ha diff.symm bad cb ca
  omega

theorem Witness.low_tips_far (w : Witness G H J W) (free : Free G H)
    (ha : a ∈ W) (hb : b ∈ W) (diff : a ≠ b) (miss : ¬ G.Adj a b)
    (da : degIn J W a = 4) (db : degIn J W b = 4)
    (sub : W \ {a,b} ⊆ S) (count : C ∈ counted G S) : Disjoint C (W \ {a,b}) := by
  by_contra hit
  have conn := w.tips_connected ha hb diff (by omega) (by omega) (by omega)
  exact w.low_tips free ha hb diff miss da db (mem_counted.mp count).2.1
    (conn_in_closed conn w.edges sub (mem_counted.mp count).2.2 hit)

end BK9.V3.Partition
