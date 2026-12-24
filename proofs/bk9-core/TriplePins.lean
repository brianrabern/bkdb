import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-! Port counts averaged over an exchange orbit. The graph supplies
the local switches and the two incidence budgets. -/
namespace TriplePins
open Finset
abbrev C := Fin 3
def good (a b c : C) := a = b ∨ a = c ∨ b = c
def mono (a b c : C) := a = b ∧ b = c
def turn (x v : C) : C := ⟨(3 - x.val - v.val) % 3, Nat.mod_lt _ (by decide)⟩

/-- If two bits omit the same color x, the four possible settings
include a monochromatic row unless some setting is rainbow. -/
theorem square (x a b c : C) (ha : a ≠ x) (hb : b ≠ x)
    (h : good a b c) (u : good (turn x a) b c) (v : good a (turn x b) c)
    (w : good (turn x a) (turn x b) c) :
    mono a b c ∨ mono (turn x a) b c ∨ mono a (turn x b) c ∨
      mono (turn x a) (turn x b) c := by
  unfold good mono at *
  revert x a b c
  decide

/-- Different omitted colors always permit a rainbow among the four settings. -/
theorem mixed (x y a b c : C) (ne : x ≠ y) (ha : a ≠ x) (hb : b ≠ y)
    (h : good a b c) (u : good (turn x a) b c) (v : good a (turn y b) c)
    (w : good (turn x a) (turn y b) c) : False := by
  unfold good at *
  revert x y a b c
  decide

theorem distinct (x y z a b c : C) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (ha : a ≠ x) (hb : b ≠ y) (hc : c ≠ z)
    (h : good a b c) (u : good (turn x a) b c) (v : good a (turn y b) c)
    (w : good a b (turn z c)) : False := by
  unfold good at *
  revert x y z a b c
  decide

variable {I R : Type} [Fintype I] [Fintype R]
structure Row (I : Type) where
  a : I → C
  b : I → C
  c : I → C
  ok : ∀ i, good (a i) (b i) (c i)
  paid : I → Prop
  k : ℕ

def Row.M (r : Row I) (i : I) := mono (r.a i) (r.b i) (r.c i)

structure Switches (r : Row I) (x y : C) where
  s : Equiv.Perm I
  t : Equiv.Perm I
  first : ∀ i, ¬ r.paid i →
    r.a i ≠ x ∧ r.a (s i) = turn x (r.a i) ∧ r.b (s i) = r.b i ∧ r.c (s i) = r.c i
  second : ∀ i, ¬ r.paid i →
    r.b i ≠ y ∧ r.a (t i) = r.a i ∧ r.b (t i) = turn y (r.b i) ∧ r.c (t i) = r.c i

/-- Reorder the entries to put a repeated omitted color first if possible.
Only switches on unpaid states are specified. -/
inductive Witness (r : Row I) : Prop
  | small (size : r.k ≤ 1)
  | same (size : r.k ≤ 3) (x : C) (s : Switches r x x)
      (both : Equiv.Perm I) (joint : ∀ i, ¬ r.paid i →
        r.a (both i) = turn x (r.a i) ∧ r.b (both i) = turn x (r.b i) ∧
        r.c (both i) = r.c i)
  | pair (size : r.k = 2) (x y : C) (ne : x ≠ y) (s : Switches r x y)
  | triple (size : r.k = 3) (x y z : C) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
      (s : Switches r x y) (third : ∀ i, ¬ r.paid i →
        r.c i ≠ z ∧ good (r.a i) (r.b i) (turn z (r.c i)))

open scoped Classical
noncomputable def total (P : I → Prop) := (univ.filter P).card

theorem preimage (p : Equiv.Perm I) (P : I → Prop) :
    total (fun i => P (p i)) ≤ total P := by
  unfold total
  exact card_le_card_of_injOn p (fun i hi => mem_filter.mpr
    ⟨mem_univ _,(mem_filter.mp hi).2⟩) p.injective.injOn

theorem split_total (P Q : I → Prop) :
    total (fun i => P i ∨ Q i) ≤ total P + total Q := by
  classical
  unfold total
  exact (card_le_card (show _ ⊆ (univ.filter P ∪ univ.filter Q) from by
    intro i h
    simp only [mem_filter] at h
    rcases h.2 with left|right
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,left⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,right⟩))).trans (card_union_le _ _)

theorem cover {P : I → Prop} (all : ∀ i, P i) : Fintype.card I ≤ total P := by
  simp [total,all]

theorem local_count (r : Row I) (hw : Witness r) :
    r.k * Fintype.card I ≤ Fintype.card I + 8 * total r.M + 2 * total r.paid := by
  classical
  cases hw with
  | small size =>
    have := Nat.mul_le_mul_right (Fintype.card I) size
    omega
  | same size x h both joint =>
    have eq (i : I) : r.paid i ∨ r.M i ∨ r.M (h.s i) ∨ r.M (h.t i) ∨ r.M (both i) := by
      by_cases hi : r.paid i
      · exact .inl hi
      right
      obtain ⟨nx,sa,sb,sc⟩ := h.first i hi
      obtain ⟨ny,ta,tb,tc⟩ := h.second i hi
      obtain ⟨da,db,dc⟩ := joint i hi
      have s := r.ok (h.s i)
      have t := r.ok (h.t i)
      have d := r.ok (both i)
      simp only [Row.M,sa,sb,sc,ta,tb,tc,da,db,dc] at s t d ⊢
      exact square x _ _ _ nx ny (r.ok i) s t d
    have n := (cover eq).trans (split_total r.paid _)
    have cut := split_total r.M (fun i => r.M (h.s i) ∨ r.M (h.t i) ∨ r.M (both i))
    have cut' := split_total (fun i => r.M (h.s i)) (fun i => r.M (h.t i) ∨ r.M (both i))
    have cut'' := split_total (fun i => r.M (h.t i)) (fun i => r.M (both i))
    have s := preimage h.s r.M
    have t := preimage h.t r.M
    have d := preimage both r.M
    have := Nat.mul_le_mul_right (Fintype.card I) size
    omega
  | pair size x y ne h =>
    have eq (i : I) : r.paid i ∨ r.paid (h.s i) := by
      by_contra! miss
      obtain ⟨nx,sa,sb,sc⟩ := h.first i miss.1
      obtain ⟨ny,ta,tb,tc⟩ := h.second i miss.1
      obtain ⟨_,da,db,dc⟩ := h.second (h.s i) miss.2
      have s := r.ok (h.s i)
      have t := r.ok (h.t i)
      have d := r.ok (h.t (h.s i))
      simp only [da,db,dc,sa,sb,sc,ta,tb,tc] at s t d
      exact mixed x y _ _ _ ne nx ny (r.ok i) s t d
    have n := (cover eq).trans (split_total r.paid _)
    have s := preimage h.s r.paid
    rw [size]
    omega
  | triple size x y z xy xz yz h third =>
    have eq (i : I) : r.paid i := by
      by_contra miss
      obtain ⟨nx,sa,sb,sc⟩ := h.first i miss
      obtain ⟨ny,ta,tb,tc⟩ := h.second i miss
      obtain ⟨nz,d⟩ := third i miss
      have s := r.ok (h.s i)
      have t := r.ok (h.t i)
      simp only [sa,sb,sc] at s
      simp only [ta,tb,tc] at t
      exact distinct x y z _ _ _ xy xz yz nx ny nz (r.ok i) s t d
    have := cover eq
    rw [size]
    omega

theorem sum_total (P : R → I → Prop) :
    ∑ r, total (P r) = ∑ i, total (fun r => P r i) := by
  classical
  unfold total
  simp only [card_filter]
  exact sum_comm

/-- In a region of pinned triangles, b terminal ports lie inside and
e exterior entries occur in crossing retained rows. A controls how many
components are reserved for the defect and d counts unused port slots. -/
theorem region [Nonempty I] (r : R → Row I) (w : ∀ s, Witness (r s))
    (t rigid b e A d : ℕ) (paidBits : I → ℕ)
    (budget : 3 * Fintype.card R + b + d = 6*t + e)
    (ports : 3 * Fintype.card R + b ≤ (∑ s, (r s).k) + 2*t + 4*rigid + e)
    (rank : ∀ i, total (fun s => (r s).M i) + paidBits i + rigid + 2*t ≤ Fintype.card R + A)
    (cost : ∀ i, total (fun s => (r s).paid i) ≤ 4 * paidBits i) :
    2*t + 4*rigid + 3*b + 2*d ≤ 3*e + 8*A := by
  have a := sum_le_sum (s := univ) (fun s _ => local_count (r s) (w s))
  rw [← sum_mul, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
      sum_total (fun s => (r s).M), sum_total (fun s => (r s).paid)] at a
  have b := sum_le_sum (s := univ) (fun i _ => rank i)
  have c := sum_le_sum (s := univ) (fun i _ => cost i)
  have NS (m n : ℕ) : m • n = m * n := by
    induction m with
    | zero => simp
    | succ m ih => rw [succ_nsmul, ih, Nat.succ_mul]
  simp only [sum_add_distrib, sum_const,card_univ,NS, ← mul_sum] at a b c
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := I))
  have m := Nat.mul_le_mul_right (Fintype.card I) ports
  have n := congrArg (fun x => x * Fintype.card I) budget
  linarith

/-- The incidence and rank bounds are hypotheses. The theorem charges
every representative failure at most four times and averages over I. -/
theorem pin_bound [Nonempty I] (r : R → Row I) (w : ∀ s, Witness (r s))
    (t loose rigid missing : ℕ) (paidBits : I → ℕ) (hL : loose ≤ t)
    (budget : Fintype.card R + 1 + missing = 2*t)
    (ports : 3 * Fintype.card R + 3 ≤
      (∑ s, (r s).k) + 2*t + 4*rigid + 4*loose)
    (rank : ∀ i, total (fun s => (r s).M i) + paidBits i + rigid + missing ≤ 2 + 2*loose)
    (cost : ∀ i, total (fun s => (r s).paid i) ≤ 4 * paidBits i) :
    2*t + 4*rigid + 6*missing ≤ 15 + 20*loose := by
  have h := region r w (t-loose) rigid 3 (6*loose) 3 (3*missing) paidBits
    (by omega) (by omega) (fun i => by have := rank i; omega) cost
  omega

omit [Fintype R] in
/-- A set of roots meeting every component suffices. Edges keep their
row labels, including when two different rows give the same endpoints. -/
theorem rooted {V : Type} [Fintype V] (s : Finset V) (e : Finset R)
    (a b : R → V)
    (cross : ∀ u : Finset V, s ⊆ u → u ≠ univ → ∃ j ∈ e,
      (a j ∈ u ∧ b j ∉ u) ∨ (b j ∈ u ∧ a j ∉ u)) :
    Fintype.card V ≤ s.card + e.card := by
  classical
  by_cases done : s = univ
  · simp [done]
  obtain ⟨j,hj,edge⟩ := cross s (Subset.refl _) done
  have add (v : V) (out : v ∉ s) (both : a j ∈ insert v s ∧ b j ∈ insert v s) :
      Fintype.card V ≤ s.card + e.card := by
    have reach : ∀ u : Finset V, insert v s ⊆ u → u ≠ univ → ∃ k ∈ e.erase j,
        (a k ∈ u ∧ b k ∉ u) ∨ (b k ∈ u ∧ a k ∉ u) := by
      intro u sub ne
      obtain ⟨k,hk,h⟩ := cross u ((subset_insert v s).trans sub) ne
      have diff : k ≠ j := by
        rintro rfl
        exact h.elim (fun p => p.2 (sub both.2)) (fun p => p.2 (sub both.1))
      exact ⟨k,mem_erase.mpr ⟨diff,hk⟩,h⟩
    have grow := rooted (insert v s) (e.erase j) a b reach
    rw [card_insert_of_notMem out] at grow
    have := card_erase_add_one hj
    omega
  rcases edge with h|h
  · exact add (b j) h.2 ⟨mem_insert_of_mem h.1,mem_insert_self _ _⟩
  exact add (a j) h.2 ⟨mem_insert_self _ _,mem_insert_of_mem h.1⟩
termination_by e.card
decreasing_by exact card_erase_lt_of_mem hj

variable {G : Type} [Fintype G]

/-- Roots on three copies of the triangles. Marked hinges are those
not chosen as a representative. -/
structure Forest (r : R → Row I) (i : I) (loose rigid : ℕ) (G : Type) [Fintype G] where
  marked : Finset G
  roots : Finset (G × C)
  capacity : roots.card + marked.card + rigid ≤ Fintype.card G + 3 + 2*loose
  a : R → G × C
  b : R → G × C
  cross : ∀ u : Finset (G × C), roots ⊆ u → u ≠ univ → ∃ j : R,
    ¬ (r j).M i ∧ ((a j ∈ u ∧ b j ∉ u) ∨ (b j ∈ u ∧ a j ∉ u))
  first : G → Finset R
  second : G → Finset R
  cap1 : ∀ g, (first g).card ≤ 2
  cap2 : ∀ g, (second g).card ≤ 2
  paid : ∀ j, (r j).paid i → ∃ g ∈ marked, j ∈ first g ∨ j ∈ second g

omit [Fintype I] in
theorem Forest.rank {r : R → Row I} {i : I} {loose rigid missing : ℕ}
    (D : Forest r i loose rigid G)
    (budget : Fintype.card R + 1 + missing = 2 * Fintype.card G) :
    total (fun s => (r s).M i) + D.marked.card + rigid + missing ≤ 2 + 2*loose := by
  have h := rooted D.roots (univ.filter fun j => ¬ (r j).M i) D.a D.b (by
    intro u hu ne
    obtain ⟨j,b,e⟩ := D.cross u hu ne
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,b⟩,e⟩)
  rw [Fintype.card_prod,show Fintype.card C = 3 from rfl] at h
  have hn := card_filter_add_card_filter_not (s := univ) (fun j => (r j).M i)
  rw [card_univ] at hn
  have := D.capacity
  unfold total
  omega

omit [Fintype I] in
theorem Forest.cost {r : R → Row I} {i : I} {loose rigid : ℕ}
    (D : Forest r i loose rigid G) :
    total (fun s => (r s).paid i) ≤ 4 * D.marked.card := by
  have sub : (univ.filter fun j => (r j).paid i) ⊆
      D.marked.biUnion (fun g => D.first g ∪ D.second g) := by
    intro j hj
    obtain ⟨g,hg,h⟩ := D.paid j (mem_filter.mp hj).2
    exact mem_biUnion.mpr ⟨g,hg,mem_union.mpr h⟩
  apply ((card_le_card sub).trans card_biUnion_le).trans
  have lim := sum_le_sum (s := D.marked) (f := fun g => (D.first g ∪ D.second g).card)
    (g := fun _ => 4) (fun g _ =>
      (card_union_le _ _).trans (Nat.add_le_add (D.cap1 g) (D.cap2 g)))
  exact lim.trans (by simp [Nat.mul_comm])

/- Count occurrences of nonmoving ports, including those in the omitted
row (none). Each such port occurs in at most two rows. -/
omit [Fintype I] in
theorem inventory {P : Type} [Fintype P] (r : R → Row I)
    (used : Option R → P → Prop) (cap : ∀ p, total (fun i => used i p) ≤ 2)
    (defect : total (used none) = 3)
    (width : ∀ s, total (used (some s)) + (r s).k = 3) :
    3 * Fintype.card R + 3 ≤ (∑ s, (r s).k) + 2 * Fintype.card P := by
  have h := sum_le_sum (s := univ) (fun p _ => cap p)
  rw [← sum_total used,Fintype.sum_option,defect] at h
  have w := sum_congr (s₁ := univ) rfl (fun s _ => width s)
  rw [sum_add_distrib] at w
  have NS (m n : ℕ) : m • n = m * n := by
    induction m with
    | zero => simp
    | succ m ih => rw [succ_nsmul, ih, Nat.succ_mul]
  simp only [sum_const,card_univ,NS] at h w
  omega

theorem obstruction [Nonempty I] {P : Type} [Fintype P]
    (r : R → Row I) (w : ∀ s, Witness (r s))
    (loose rigid missing : ℕ) (hL : loose ≤ Fintype.card G) (D : ∀ i, Forest r i loose rigid G)
    (budget : Fintype.card R + 1 + missing = 2 * Fintype.card G)
    (used : Option R → P → Prop) (cap : ∀ p, total (fun i => used i p) ≤ 2)
    (defect : total (used none) = 3)
    (width : ∀ s, total (used (some s)) + (r s).k = 3)
    (static : Fintype.card P ≤ Fintype.card G + 2*rigid + 2*loose) :
    2 * Fintype.card G + 4*rigid + 6*missing ≤ 15 + 20*loose := by
  have inv := inventory r used cap defect width
  exact pin_bound r w _ _ _ missing (fun i => (D i).marked.card) hL budget
    (by omega) (fun i => (D i).rank budget) (fun i => (D i).cost)

#print axioms local_count
#print axioms region
#print axioms obstruction
end TriplePins
