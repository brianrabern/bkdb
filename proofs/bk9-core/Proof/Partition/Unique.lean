import Partition.Charge

/-! # A353 v2 IV §2. Equal-cost releases at a unique five -/

namespace BK9.V3.Partition

open Finset

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {B H L Q : Finset V} {x y : V}

structure Unique (G : SimpleGraph V) (L Q : Finset V) : Prop where
  sub : Q ⊆ L
  five : G.IsNClique 5 Q
  only : ∀ A ⊆ L, G.IsNClique 5 A → A = Q

omit [DecidableEq V] in
theorem Unique.no (u : Unique G L Q) : ¬ Free G L := fun h => h Q u.sub u.five

theorem Unique.release (u : Unique G L Q) (hy : y ∈ Q) : Free G (L.erase y) := by
  intro A sub five
  have eq := u.only A (sub.trans (erase_subset _ _)) five
  subst A
  exact notMem_erase _ _ (sub hy)

variable [DecidableRel G.Adj] [Fintype V]

theorem Primary.ordinary_excess (h : Primary G B H) (hx : Hole B H x)
    (u : Unique G (insert x B) Q)
    (small : cost G (insert x B) ≤ cost G B + 4) :
    excess G (insert x B \ Q) Q ≤ 1 := by
  by_contra! big
  obtain ⟨y, hy, lt⟩ := charge_detected (lt_trans (by decide : 0 < 1) big)
  have cmp := (h.release_compare hx (u.sub hy) (u.release hy)).1
  have formula := charge_formula u.sub u.five hy
  omega

/-- The initial ordinary test at x propagates to all five rows. -/
theorem Primary.ordinary_exchange (h : Primary G B H) (hx : Hole B H x)
    (u : Unique G (insert x B) Q)
    (small : cost G (insert x B) ≤ cost G B + 4) (hy : y ∈ Q) :
    cost G ((insert x B).erase y) = cost G B ∧ Primary G ((insert x B).erase y) H := by
  have xq := five_mem h.left u.sub u.five
  have f := charge_formula u.sub u.five hy
  have g := charge_formula u.sub u.five xq
  rw [erase_insert hx.1] at g
  have bound := h.ordinary_excess hx u small
  have lo := excess_erase G (insert x B \ Q) Q x
  have hi := excess_erase G (insert x B \ Q) Q y
  have eq : cost G ((insert x B).erase y) = cost G B := by omega
  exact ⟨eq, (h.release_compare hx (u.sub hy) (u.release hy)).2 eq.le⟩

theorem Primary.four_ordinary (h : Primary G B H) (hx : Hole B H x)
    (bound : G.degree x ≤ 9) (degree : degIn G B x = 4) :
    ∃ Q, Unique G (insert x B) Q ∧ cost G (insert x B) ≤ cost G B + 4 := by
  have no : ¬ Free G (insert x B) := fun ok => by
    have := (h.feasible bound hx ok).1
    omega
  obtain ⟨Q, sub, five, _⟩ := activation h.left no
  have g := h.activation_gain hx no
  refine ⟨Q, ⟨sub, five, ?_⟩, by omega⟩
  intro A sa ha
  have support := five_support h.left sub five
  have bound' := card_insert_le x (anchors G B x)
  unfold degIn at degree
  have size : (insert x (anchors G B x)).card ≤ 5 := by omega
  exact (eq_of_subset_of_card_le (five_support h.left sa ha) (size.trans ha.card_eq.ge)).trans
    (eq_of_subset_of_card_le support (size.trans five.card_eq.ge)).symm

/-- A row at a nonordinary unique five has deletion decrease five exactly
when deleting it reduces the exterior charge. -/
theorem Primary.nonordinary_iff (h : Primary G B H) (hx : Hole B H x)
    (u : Unique G (insert x B) Q) (big : cost G (insert x B) = cost G B + 5)
    (hy : y ∈ Q) :
    cost G (insert x B) = cost G ((insert x B).erase y) + 5 ↔
      excess G (insert x B \ Q) (Q.erase y) < excess G (insert x B \ Q) Q := by
  have xq := five_mem h.left u.sub u.five
  have f := charge_formula u.sub u.five hy
  have g := charge_formula u.sub u.five xq
  rw [erase_insert hx.1] at g
  have cmp := (h.release_compare hx (u.sub hy) (u.release hy)).1
  omega

theorem Primary.nonordinary_exchange (h : Primary G B H) (hx : Hole B H x)
    (bound : ∀ v, G.degree v ≤ 9) (u : Unique G (insert x B) Q)
    (big : cost G (insert x B) = cost G B + 5) (hy : y ∈ Q)
    (hit : excess G (insert x B \ Q) (Q.erase y) < excess G (insert x B \ Q) Q) :
    Primary G ((insert x B).erase y) H ∧ degIn G (insert x B) y = 5 ∧
      G.IsNClique 4 (anchors G H y) := by
  have eq := (h.nonordinary_iff hx u big hy).mpr hit
  obtain ⟨next, _, _, degree, opp⟩ :=
    h.five_release hx bound u.no (u.sub hy) (u.release hy) eq.ge
  exact ⟨next, degree, opp⟩

end BK9.V3.Partition
