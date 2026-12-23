import Partition.State
import LargeFive

/-! # A353 v2 IV §1. Feasible fillings and nonlarge initial holes -/

namespace BK9.V3.Partition

open Finset

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {B H A : Finset V} {x : V}

theorem activation (h : Free G B) (no : ¬ Free G (insert x B)) :
    ∃ Q ⊆ insert x B, G.IsNClique 5 Q ∧ x ∈ Q := by
  unfold Free at no
  push Not at no
  obtain ⟨Q, sub, five⟩ := no
  refine ⟨Q, sub, five, ?_⟩
  by_contra miss
  exact h Q (fun y hy => (mem_insert.mp (sub hy)).resolve_left
    (fun e => miss (e ▸ hy))) five

variable [DecidableRel G.Adj]

theorem four_of_activation (h : Free G B) (no : ¬ Free G (insert x B)) :
    ∃ Q ⊆ anchors G B x, G.IsNClique 4 Q := by
  obtain ⟨Q, sub, five, hx⟩ := activation h no
  refine ⟨Q.erase x, ?_, five.erase_of_mem hx⟩
  intro y hy
  obtain ⟨ne, mem⟩ := mem_erase.mp hy
  exact mem_anchors.mpr ⟨(mem_insert.mp (sub mem)).resolve_left ne,
    five.isClique hx mem ne.symm⟩

omit [DecidableRel G.Adj] in
theorem lost_of_touch (fresh : x ∉ B) (ha : A ∈ counted G B)
    (hit : ∃ y ∈ A, G.Adj x y) : A ∈ lost G B x := by
  obtain ⟨y, mem, e⟩ := hit
  refine mem_sdiff.mpr ⟨ha, fun h => ?_⟩
  exact fresh ((mem_counted.mp ha).1 ((mem_counted.mp h).2.2 y mem x
    (mem_insert_self _ _) e.symm))

variable [Fintype V]

theorem Primary.hole_lower (h : Primary G B H) (hx : Hole B H x) :
    4 ≤ degIn G B x := by
  by_cases ok : Free G (insert x B)
  · have gain := h.gain hx ok
    rcases insertion_bound (G := G) hx.1 with small | ⟨_, eq⟩ <;> omega
  obtain ⟨Q, sub, four⟩ := four_of_activation h.left ok
  exact four.card_eq.ge.trans (card_le_card sub)

theorem Primary.hole_upper (h : Primary G B H) (bound : G.degree x ≤ 9)
    (hx : Hole B H x) : degIn G B x ≤ 5 := by
  have sum := degIn_le_degree (G := G) (B ∪ H) x
  rw [degIn_union h.disj] at sum
  have := h.flip.hole_lower hx.flip
  omega

/-- Every feasible insertion has five contacts, preserves the complete list
of counted components and cannot see another hole. -/
theorem Primary.feasible (h : Primary G B H) (bound : G.degree x ≤ 9)
    (hx : Hole B H x) (ok : Free G (insert x B)) :
    degIn G B x = 5 ∧ cost G (insert x B) = cost G B + 5 ∧
    counted G (insert x B) = counted G B ∧
    ∀ y, Hole B H y → ¬ G.Adj x y := by
  have gain := h.gain hx ok
  have upper := h.hole_upper bound hx
  rcases insertion_bound (G := G) hx.1 with small | ⟨none, eq⟩
  · omega
  have degree : degIn G B x = 5 := by omega
  refine ⟨degree, by omega, ?_, ?_⟩
  · have noLost : (lost G B x).card = 0 := by omega
    exact Subset.antisymm (sdiff_eq_empty_iff_subset.mp none)
      (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp noLost))
  intro y hy adj
  have ne : y ∉ B ∪ H := fun m => (mem_union.mp m).elim hy.1 hy.2
  have sub : insert y (anchors G (B ∪ H) x) ⊆ anchors G univ x :=
    insert_subset (mem_anchors.mpr ⟨mem_univ _, adj⟩) (filter_subset_filter _ (subset_univ _))
  have le := card_le_card sub
  rw [card_insert_of_notMem (fun hm => ne (mem_anchors.mp hm).1)] at le
  change degIn G (B ∪ H) x + 1 ≤ degIn G univ x at le
  rw [degIn_union h.disj, degIn_univ] at le
  have := h.flip.hole_lower hx.flip
  omega

theorem Primary.hole_four (h : Primary G B H) (bound : G.degree x ≤ 9)
    (hx : Hole B H x) (d : degIn G B x = 4) :
    G.IsNClique 4 (anchors G B x) := by
  have no : ¬ Free G (insert x B) := fun ok => by
    have := (h.feasible bound hx ok).1
    omega
  obtain ⟨Q, sub, four⟩ := four_of_activation h.left no
  have eq := eq_of_subset_of_card_le sub (d.le.trans four.card_eq.ge)
  exact eq ▸ four

theorem First.blocked (h : First G B H) (bound : G.degree x ≤ 9)
    (hx : Hole B H x) : ¬ Free G (insert x B) := by
  intro ok
  have next := h.fill hx ok (h.feasible bound hx ok).2.1.le
  have min := h.fewest _ _ next
  have before := holes_eq h.disj
  have after := holes_eq next.disj
  rw [card_insert_of_notMem hx.1] at after
  omega

theorem Primary.opposite (h : Primary G B H) (bound : G.degree x ≤ 9)
    (mem : x ∈ B) (eq : cost G B = cost G (B.erase x) + 5) :
    degIn G B x = 5 ∧ G.IsNClique 4 (anchors G H x) ∧
    counted G B = counted G (B.erase x) := by
  have next := h.omit_vertex mem eq
  have hx : Hole (B.erase x) H x := ⟨notMem_erase _ _, disjoint_left.mp h.disj mem⟩
  have ok : Free G (insert x (B.erase x)) := by rw [insert_erase mem]; exact h.left
  obtain ⟨degree, _, same, _⟩ := next.feasible bound hx ok
  rw [insert_erase mem] at same
  have both := degIn_le_degree (G := G) (B.erase x ∪ H) x
  rw [degIn_union next.disj] at both
  have lower := next.flip.hole_lower hx.flip
  refine ⟨?_, next.flip.hole_four bound hx.flip (by omega), same⟩
  have e : anchors G (B.erase x) x = anchors G B x := by
    ext y
    simp only [mem_anchors, mem_erase]
    exact ⟨fun a => ⟨a.1.2, a.2⟩, fun a => ⟨⟨a.2.ne.symm, a.1⟩, a.2⟩⟩
  unfold degIn at degree ⊢
  rwa [e] at degree

section Minimum

variable {W : Type} [DecidableEq W] [Fintype W] {J : SimpleGraph W}
  [DecidableRel J.Adj] {L R : Finset W} {z : W}

/-- The initial tie removes all large holes. The two forbidden fives
would otherwise fit nine distinct vertices into at most eight. -/
theorem First.nonlarge (h : First J L R) (m : Reverse.Minimum J) (hz : Hole L R z) :
    ¬ ∃ K, J.IsNClique 7 K ∧ z ∈ K := by
  rintro ⟨K, seven, zk⟩
  obtain ⟨Q, qsub, qfive, zq⟩ := activation h.left (h.blocked (m.degree_le z) hz)
  obtain ⟨P, psub, pfive, zp⟩ := activation h.right (h.flip.blocked (m.degree_le z) hz.flip)
  obtain ⟨A, a, qa⟩ := Tips.five_in_seven m seven qfive
    (not_disjoint_iff.mpr ⟨z, zk, zq⟩)
  obtain ⟨D, d, pd⟩ := Tips.five_in_seven m seven pfive
    (not_disjoint_iff.mpr ⟨z, zk, zp⟩)
  have upper := Tips.union_ten m a d (not_disjoint_iff.mpr ⟨z, qa zq, pd zp⟩)
  have sizes := card_union_add_card_inter A D
  rw [a.card_eq, d.card_eq] at sizes
  have eight := Tips.union_eight m a d (by omega)
  have le := card_le_card (union_subset_union qa pd)
  have inter : Q ∩ P ⊆ {z} := by
    intro u hu
    obtain ⟨uq, up⟩ := mem_inter.mp hu
    by_cases ne : u = z
    · exact mem_singleton.mpr ne
    exact (disjoint_left.mp h.disj ((mem_insert.mp (qsub uq)).resolve_left ne)
      ((mem_insert.mp (psub up)).resolve_left ne)).elim
  have small := card_le_card inter
  rw [card_singleton] at small
  have count := card_union_add_card_inter Q P
  rw [qfive.card_eq, pfive.card_eq] at count
  omega

theorem initial (m : Reverse.Minimum J) :
    ∃ L R, First J L R ∧ ∀ z, Hole L R z → ¬ ∃ K, J.IsNClique 7 K ∧ z ∈ K := by
  obtain ⟨L, R, h⟩ := exists_first J
  exact ⟨L, R, h, fun _ hz => h.nonlarge m hz⟩

end Minimum

end BK9.V3.Partition
