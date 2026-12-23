import TriplePalettes

/-! # A353 v2 III §2, distinct exterior ends for three independent tips -/

open Finset
namespace BK9.V3.Tips
open MuleLists MuleLemmas

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Join z to the at most two exterior neighbours of u. Two contacts into
the deleted set pay the cost at z, and u itself pays at every leaf. -/
theorem avoid_row (m : ChildMinimal G) {Q : Finset V} {z u : V}
    (hu : u ∈ Q) (hz : z ∉ Q) (miss : ¬ G.Adj z u)
    (small : degIn G (univ \ Q) u ≤ 2) (paid : 2 ≤ degIn G Q z) :
    ∃ c, Good G c (univ \ Q) ∧ c z ∉ seen G c (univ \ Q) u := by
  let X := anchors G (univ \ Q) u
  let J := fun a b => (a = z ∧ b ∈ X) ∨ (b = z ∧ a ∈ X)
  have cap : X.card ≤ 2 := small
  have zn : z ∉ X := fun i => miss (mem_anchors.mp i).2.symm
  have sym (a b) (h : J a b) : J b a := h.symm
  have irr (a) : ¬ J a a := by
    rintro (⟨rfl, i⟩ | ⟨rfl, i⟩) <;> exact zn i
  have ends (a b) (h : J a b) : a ∈ insert z X := by
    rcases h with ⟨e, _⟩ | ⟨_, i⟩
    · exact mem_insert.mpr (.inl e)
    · exact mem_insert_of_mem i
  obtain ⟨c, good, diff⟩ := add_edges m (J := J) (Q := Q) (T := insert z X)
    ⟨u, hu⟩ (by have := card_insert_le z X; omega) sym irr ends (by
      intro a
      by_cases e : a = z
      · subst a
        refine ⟨X, anchors G Q z, ?_, cap, cap.trans paid,
          fun _ h => (mem_anchors.mp h).1, fun _ h => (mem_anchors.mp h).2⟩
        intro b h
        exact h.elim And.right (fun j => (zn j.2).elim)
      by_cases i : a ∈ X
      · refine ⟨{z}, {u}, ?_, by simp, le_rfl, singleton_subset_iff.mpr hu, ?_⟩
        · intro b h
          exact mem_singleton.mpr (h.elim (fun j => (e j.1).elim) And.left)
        · intro y hy
          rw [mem_singleton.mp hy]
          exact (mem_anchors.mp i).2.symm
      · refine ⟨∅, ∅, ?_, by simp, le_rfl, empty_subset _, by simp⟩
        intro b h
        exact (h.elim (fun j => e j.1) (fun j => i j.2)).elim)
  refine ⟨c, good, ?_⟩
  intro h
  obtain ⟨q, hq, e, eq⟩ := mem_seen.mp h
  exact diff z q hz (mem_sdiff.mp hq).2 (.inl ⟨rfl, mem_anchors.mpr ⟨hq, e⟩⟩) eq.symm

namespace Triple

variable {F Y : Finset V}

/-- The fifth vertex of F, the three tips and another completion would
give five common neighbours of a four. -/
theorem misses_core (s : Triple G F Y) (m : ChildMinimal G) {z : V} (hz : z ∉ F ∪ Y) :
    ∃ u ∈ F, ¬ G.Adj z u := by
  by_contra! full
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < F.card by rw [s.core.card_eq]; decide)
  obtain ⟨a, b, c, d, ab, ac, ad, bc, bd, cd, eq⟩ := card_eq_four.mp
    (show (F.erase v).card = 4 by rw [card_erase_of_mem hv, s.core.card_eq])
  have members (i) (hi : i ∈ ({a,b,c,d} : Finset V)) : i ∈ F.erase v := eq.symm ▸ hi
  have clique {i j : V} (hi : i ∈ F.erase v) (hj : j ∈ F.erase v) (ne : i ≠ j) :=
    s.core.isClique (mem_erase.mp hi).2 (mem_erase.mp hj).2 ne
  have ea := members a (by simp)
  have eb := members b (by simp)
  have ec := members c (by simp)
  have ed := members d (by simp)
  have all (w : V) (i : w ∈ insert z (insert v Y)) (r : V) (j : r ∈ F.erase v) :
      G.Adj w r := by
    obtain ⟨rv, rf⟩ := mem_erase.mp j
    rcases mem_insert.mp i with rfl | i
    · exact full _ rf
    rcases mem_insert.mp i with rfl | k
    · exact s.core.isClique hv rf rv.symm
    · exact s.join w k r rf
  have h := m.card_le_four (clique ea eb ab) (clique ea ec ac) (clique ea ed ad)
    (clique eb ec bc) (clique eb ed bd) (clique ec ed cd) (insert z (insert v Y))
    (fun w i => ⟨all w i _ ea, all w i _ eb, all w i _ ec, all w i _ ed⟩)
  have zv : z ≠ v := fun e => hz (mem_union_left _ (e.symm ▸ hv))
  have zy : z ∉ Y := fun i => hz (mem_union_right _ i)
  rw [card_insert_of_notMem (by simp [zv, zy]),
    card_insert_of_notMem (disjoint_left.mp s.disj hv), s.size] at h
  omega

/-- An exterior vertex hitting two display rows must have a colour in A,
even when both hits are tips. A two-edge star forces the opposite. -/
theorem at_most_one (s : Triple G F Y) (m : ChildMinimal G) {z : V}
    (hz : z ∉ F ∪ Y) : degIn G (F ∪ Y) z ≤ 1 := by
  by_contra! many
  obtain ⟨u, hu, miss⟩ := s.misses_core m hz
  obtain ⟨c, hc, avoid⟩ := avoid_row m (mem_union_left _ hu) hz miss
    (s.core_cap m hu) many
  obtain ⟨A, _, rows, _, sep⟩ := s.palette m hc
  rw [rows u hu] at avoid
  have out : z ∈ univ \ (F ∪ Y) := mem_sdiff.mpr ⟨mem_univ _, hz⟩
  have contact (v : V) (hv : v ∈ anchors G (F ∪ Y) z) :
      v ∈ Y ∧ c z ∈ seen G c (univ \ (F ∪ Y)) v \ A := by
    obtain ⟨i, e⟩ := mem_anchors.mp hv
    have j : c z ∈ seen G c (univ \ (F ∪ Y)) v := mem_seen.mpr ⟨z, out, e.symm, rfl⟩
    refine ⟨?_, mem_sdiff.mpr ⟨j, avoid⟩⟩
    rcases mem_union.mp i with f | y
    · rw [rows v f] at j
      exact (avoid j).elim
    · exact y
  obtain ⟨v, i, w, j, ne⟩ := one_lt_card.mp many
  exact disjoint_left.mp (sep (contact v i).1 (contact w j).1 ne)
    (contact v i).2 (contact w j).2

/-- Exactly 22 edges leave the display and have 22 distinct exterior ends. -/
theorem twenty_two (s : Triple G F Y) (m : ChildMinimal G) :
    (∑ v ∈ F ∪ Y, degIn G (univ \ (F ∪ Y)) v) = 22 ∧
    (nb G (univ \ (F ∪ Y)) (F ∪ Y)).card = 22 ∧
    ∀ z ∉ F ∪ Y, degIn G (F ∪ Y) z ≤ 1 := by
  obtain ⟨u, hu⟩ := card_pos.mp (show 0 < F.card by rw [s.core.card_eq]; decide)
  have proper : univ \ (F ∪ Y) ≠ univ := by
    intro eq
    have : u ∈ univ \ (F ∪ Y) := eq.symm ▸ mem_univ u
    exact (mem_sdiff.mp this).2 (mem_union_left _ hu)
  obtain ⟨c, hc⟩ : ∃ c, Good G c (univ \ (F ∪ Y)) := m.colOn proper
  obtain ⟨A, sz, rows, tips, _⟩ := s.palette m hc
  have total : (∑ v ∈ F ∪ Y, degIn G (univ \ (F ∪ Y)) v) = 22 := by
    rw [sum_union s.disj, sum_const_nat (m := 2) (by
      intro v hv
      have e := card_seen_le (G := G) c (univ \ (F ∪ Y)) v
      rw [rows v hv, sz] at e
      exact le_antisymm (s.core_cap m hv) e),
      sum_const_nat (m := 4) (by
        intro y hy
        have e := card_seen_le (G := G) c (univ \ (F ∪ Y)) y
        rw [tips y hy] at e
        exact le_antisymm (s.tip_cap m hy) e), s.core.card_eq, s.size]
  refine ⟨total, ?_, fun z hz => s.at_most_one m hz⟩
  unfold nb
  rw [card_biUnion]
  · exact total
  intro v i w j ne
  apply disjoint_left.mpr
  intro z hz h
  obtain ⟨k, e⟩ := mem_anchors.mp hz
  exact ne (card_le_one.mp (s.at_most_one m (mem_sdiff.mp k).2)
    _ (mem_anchors.mpr ⟨i, e.symm⟩) _ (mem_anchors.mpr ⟨j, (mem_anchors.mp h).2.symm⟩))

end Triple
end BK9.V3.Tips
