import Partition.Extra

/-! # A353 v2 V §3. Incidences in a counted tree after two independent deletions -/

namespace BK9.V3.Partition
open Finset

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A B C D W : Finset V} {p q : V}

theorem incidence_max (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V) :
    incidences G W ≤ W.card * (W.card - 1) := by
  have h := sum_le_card_nsmul W (fun u => degIn G W u) (W.card - 1)
    (fun _ hu => deg_le_erase hu)
  rwa [smul_eq_mul] at h

/-- Each bridge contributes at most two incidences. Each node with
i occupied rows contributes at most i(i-1). -/
theorem Tree.sharp (tree : Tree G A) (sub : W ⊆ A) (h : W.Nonempty) :
    2 * incidences G W + 4 ≤ 7 * W.card := by
  induction tree generalizing W with
  | node four =>
    have hi := (card_le_card sub).trans four.card_eq.le
    have lo := card_pos.mpr h
    have bound := incidence_max G W
    interval_cases W.card <;> omega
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
    have left := ih inter_subset_right l
    have right := jh inter_subset_right r
    omega

theorem Bridge.min_part (b : Bridge G A B p q) (sub : C ⊆ A) (sub' : D ⊆ B)
    (h : C.Nonempty) (low : ∀ u ∈ C, 2 ≤ degIn G (C ∪ D) u) : 3 ≤ C.card := by
  have hi := b.cross sub sub'
  have sum := sum_le_sum low
  simp_rw [sum_const,smul_eq_mul,degIn_union (b.disj.mono sub sub'),sum_add_distrib] at sum
  have lo := card_pos.mpr h
  have bound := incidence_max G C
  unfold incidences at bound
  by_contra! small
  interval_cases C.card <;> omega

/-- At the density forced by a five-critical graph with two degree-four
vertices deleted, the only possible remainder in a counted tree is a four. -/
theorem Tree.dense_tips (tree : Tree G A) (sub : W ⊆ A) (size : 4 ≤ W.card)
    (low : ∀ u ∈ W, 2 ≤ degIn G W u)
    (dense : 9 * W.card ≤ 2 * incidences G W + 19) : G.IsNClique 4 W := by
  have cap := tree.sharp sub (card_pos.mp (by omega))
  have hi : W.card ≤ 7 := by omega
  clear cap
  induction tree with
  | node four =>
    rw [eq_of_subset_of_card_le sub (four.card_eq.le.trans size)]
    exact four
  | @join A B p q _ _ b ih jh =>
    by_cases ha : W ⊆ A
    · exact ih ha
    by_cases hb : W ⊆ B
    · exact jh hb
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
    have c := b.min_part inter_subset_right (D := W ∩ B) inter_subset_right l
      (fun u hu => by rw [split]; exact low _ (mem_inter.mp hu).1)
    have d := b.symm.min_part inter_subset_right (D := W ∩ A) inter_subset_right r
      (fun u hu => by rw [union_comm,split]; exact low _ (mem_inter.mp hu).1)
    have small (S : Finset V) (lo : 3 ≤ S.card) (hi : S.card ≤ 4) :
        incidences G S + 12 ≤ 6 * S.card := by
      have := incidence_max G S
      interval_cases S.card <;> omega
    have first := small _ c (by omega)
    have second := small _ d (by omega)
    omega

end BK9.V3.Partition
