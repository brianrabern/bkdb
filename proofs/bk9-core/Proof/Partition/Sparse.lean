import Partition.Insertion

/-!
# A353 v2 IV §1. An incidence bound replaces the end-node argument

For a nonempty vertex set inside one counted tree, four times its size
minus its degree sum is at least four. For five or more vertices it is
at least six. Indeed any two nonempty parts across a bridge have deficits
at least four each, and the bridge can account for at most two incidences.
-/

namespace BK9.V3.Partition

open Finset

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A B C D W : Finset V} {x p q : V}

theorem anchors_subset_erase (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V) (x : V) :
    anchors G W x ⊆ W.erase x := by
  intro y h
  obtain ⟨hy, e⟩ := mem_anchors.mp h
  exact mem_erase.mpr ⟨e.ne.symm, hy⟩

theorem deg_le_erase (hx : x ∈ W) : degIn G W x ≤ W.card - 1 := by
  rw [← card_erase_of_mem hx]
  exact card_le_card (anchors_subset_erase G W x)

theorem Bridge.cross (b : Bridge G A B p q) (sub : C ⊆ A) (sub' : D ⊆ B) :
    (∑ u ∈ C, degIn G D u) ≤ 1 := by
  have each (u : V) (hu : u ∈ C) : degIn G D u ≤ if u = p then 1 else 0 := by
    split
    · apply card_le_one.mpr
      intro v hv w hw
      obtain ⟨vd, ev⟩ := mem_anchors.mp hv
      obtain ⟨wd, ew⟩ := mem_anchors.mp hw
      exact (b.only _ (sub hu) _ (sub' vd) ev).2.trans
        (b.only _ (sub hu) _ (sub' wd) ew).2.symm
    rename_i ne
    apply Nat.le_of_eq
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro v hv
    obtain ⟨vd, ev⟩ := mem_anchors.mp hv
    exact ne (b.only _ (sub hu) _ (sub' vd) ev).1
  apply (sum_le_sum each).trans
  rw [sum_ite_eq']
  split <;> decide

theorem Bridge.incidence_bound (b : Bridge G A B p q) (sub : C ⊆ A) (sub' : D ⊆ B) :
    incidences G (C ∪ D) ≤ incidences G C + incidences G D + 2 := by
  have disj := b.disj.mono sub sub'
  have left := b.cross sub sub'
  have right := b.symm.cross sub' sub
  unfold incidences
  rw [sum_union disj]
  simp_rw [degIn_union disj, sum_add_distrib]
  omega

private theorem small (h : W.Nonempty) (le : W.card ≤ 4) :
    incidences G W + 4 ≤ 4 * W.card := by
  have k := sum_le_card_nsmul W (fun u => degIn G W u) (W.card - 1)
    (fun _ hu => deg_le_erase hu)
  rw [smul_eq_mul] at k
  have pos := card_pos.mpr h
  unfold incidences
  have num : W.card * (W.card - 1) + 4 ≤ 4 * W.card := by
    interval_cases W.card <;> decide
  omega

theorem Tree.sparse (tree : Tree G A) (sub : W ⊆ A) (h : W.Nonempty) :
    incidences G W + 4 ≤ 4 * W.card ∧
      (5 ≤ W.card → incidences G W + 6 ≤ 4 * W.card) := by
  induction tree generalizing W with
  | node four =>
    have le := (card_le_card sub).trans four.card_eq.le
    exact ⟨small h le, fun _ => by omega⟩
  | @join A B p q _ _ b ih jh =>
    by_cases ha : W ⊆ A
    · exact ih ha h
    by_cases hb : W ⊆ B
    · exact jh hb h
    obtain ⟨x, hx, nx⟩ := not_subset.mp ha
    obtain ⟨y, hy, ny⟩ := not_subset.mp hb
    have l : (W ∩ A).Nonempty :=
      ⟨_, mem_inter.mpr ⟨hy, (mem_union.mp (sub hy)).resolve_right ny⟩⟩
    have r : (W ∩ B).Nonempty :=
      ⟨_, mem_inter.mpr ⟨hx, (mem_union.mp (sub hx)).resolve_left nx⟩⟩
    have split : W ∩ A ∪ W ∩ B = W := by
      rw [← inter_union_distrib_left, inter_eq_left.mpr sub]
    have cross := b.incidence_bound (C := W ∩ A) (D := W ∩ B)
      inter_subset_right inter_subset_right
    have num := card_union_of_disjoint
      (b.disj.mono (show W ∩ A ⊆ A from inter_subset_right)
        (show W ∩ B ⊆ B from inter_subset_right))
    rw [split] at cross num
    have left := (ih inter_subset_right l).1
    have right := (jh inter_subset_right r).1
    constructor <;> omega

end BK9.V3.Partition
