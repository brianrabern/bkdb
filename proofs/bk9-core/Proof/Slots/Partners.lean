import Slots.Contacts

/-! # A353 v2 XIII and XV. Canonical moving edges across the family -/

namespace BK9.V3.Slots.Displays

open Finset SimpleGraph
open scoped Classical

variable {S N V : Type*} [DecidableEq V] {G : SimpleGraph V} {R : Restriction S N V}
  (D : Displays G R)

theorem reverse {x y : V} (p : D.partner x y) : D.partner y x := by
  obtain ⟨s, h⟩ := p
  exact ⟨s, D.symm s x y h⟩

theorem separate {n m : N} {x y : V} (hx : x ∈ R.family.pool n)
    (hy : y ∈ R.family.pool m) (p : D.partner x y) : n ≠ m := by
  rintro rfl
  obtain ⟨s, h⟩ := p
  exact (D.apart s x y h).2 (D.clique n hx hy (D.apart s x y h).1)

variable [Fintype V]

/-- One edge for each unordered pair, regardless of the number of witnessing states. -/
abbrev Edge := {p : V × V // (Fintype.equivFin V) p.1 < (Fintype.equivFin V) p.2 ∧
  D.partner p.1 p.2 ∧ (∃ n, p.1 ∈ R.family.pool n) ∧ (∃ m, p.2 ∈ R.family.pool m)}

noncomputable def left (e : D.Edge) := e.property.2.2.1.choose
noncomputable def right (e : D.Edge) := e.property.2.2.2.choose

theorem left_mem (e : D.Edge) : e.val.1 ∈ R.family.pool (D.left e) :=
  e.property.2.2.1.choose_spec

theorem right_mem (e : D.Edge) : e.val.2 ∈ R.family.pool (D.right e) :=
  e.property.2.2.2.choose_spec

theorem distinct (e : D.Edge) : D.left e ≠ D.right e :=
  D.separate (D.left_mem e) (D.right_mem e) e.property.2.1

/-- No moving pair is lost when choosing the order for the endpoints. -/
theorem edge_of_partner {n m : N} {x y : V} (hx : x ∈ R.family.pool n)
    (hy : y ∈ R.family.pool m) (p : D.partner x y) :
    ∃ e : D.Edge, e.val = (x,y) ∨ e.val = (y,x) := by
  have ne : Fintype.equivFin V x ≠ Fintype.equivFin V y := by
    obtain ⟨s, h⟩ := p
    exact fun eq => (D.apart s x y h).1 ((Fintype.equivFin V).injective eq)
  rcases lt_or_gt_of_ne ne with hl | hr
  · exact ⟨⟨(x,y), hl, p, ⟨n, hx⟩, ⟨m, hy⟩⟩, Or.inl rfl⟩
  exact ⟨⟨(y,x), hr, D.reverse p, ⟨m, hy⟩, ⟨n, hx⟩⟩, Or.inr rfl⟩

variable [DecidableEq N]

noncomputable def candidate (n : N) (e : D.Edge) :=
  if n = D.left e then e.val.1 else e.val.2

noncomputable def other (n : N) (e : D.Edge) :=
  if n = D.left e then e.val.2 else e.val.1

theorem paired (n : N) (e : D.Edge) : D.partner (D.candidate n e) (D.other n e) := by
  unfold candidate other
  split
  · exact e.property.2.1
  exact D.reverse e.property.2.1

theorem incidence (n : N) (e : D.Edge) (h : n = D.left e ∨ n = D.right e) :
    D.candidate n e ∈ (D.node n).eligible := by
  rcases h with rfl | rfl
  · rw [candidate, ite_eq_left rfl]
    exact D.eligible (D.left_mem e) (D.right_mem e) e.property.2.1
  rw [candidate, ite_eq_right (D.distinct e).symm]
  exact D.eligible (D.right_mem e) (D.left_mem e) (D.reverse e.property.2.1)

theorem injective (n : N) (e f : D.Edge) (he : n = D.left e ∨ n = D.right e)
    (eq : D.candidate n e = D.candidate n f) : e = f := by
  have mem := (mem_sdiff.mp (mem_sdiff.mp (D.incidence n e he)).1).1
  obtain ⟨s, p⟩ := D.paired n e
  obtain ⟨t, q⟩ := D.paired n f
  rw [← eq] at q
  have mate := D.unique n _ mem s t _ _ p q
  have le := e.property.1
  have lf := f.property.1
  apply Subtype.ext
  unfold candidate at eq
  unfold other at mate
  split_ifs at eq mate
  · exact Prod.ext eq mate
  · rw [eq, mate] at le
    exact (lt_asymm le lf).elim
  · rw [eq, mate] at le
    exact (lt_asymm le lf).elim
  exact Prod.ext mate eq

noncomputable def matching : Matching D.Edge R.family.pool R.family.occupancy where
  node := D.node
  u := D.left
  v := D.right
  distinct := D.distinct
  candidate := D.candidate
  eligible := D.incidence
  unique := fun n e f he _ => D.injective n e f he

/-- Every actual terminal pair between candidates at the chosen state is
a surviving original edge, so the discard bounds apply to it. -/
theorem surviving_edge {n m : N} {s : S} {x y : V} (hx : x ∈ R.family.pool n)
    (hy : y ∈ R.family.pool m) (p : D.pair s x y) :
    ∃ e : D.Edge, (e.val = (x,y) ∨ e.val = (y,x)) ∧ D.matching.survives R.family s e := by
  obtain ⟨e, order⟩ := D.edge_of_partner hx hy ⟨s, p⟩
  have he : D.pair s e.val.1 e.val.2 := by
    rcases order with h | h
    · rw [h]
      exact p
    rw [h]
    exact D.symm _ _ _ p
  refine ⟨e, order, ?_⟩
  intro k inc
  change k = D.left e ∨ k = D.right e at inc
  change R.family.high s k (D.candidate k e)
  rcases inc with rfl | rfl
  · rw [candidate, ite_eq_left rfl]
    exact ⟨(D.tip _ _ (D.left_mem e) _ _ he).1, D.left_mem e⟩
  rw [candidate, ite_eq_right (D.distinct e).symm]
  exact ⟨(D.tip _ _ (D.right_mem e) _ _ (D.symm _ _ _ he)).1, D.right_mem e⟩

theorem realize [Fintype N] [Fintype S] :
    ∃ blocked s, Matching.Solution R.family D.matching blocked s := by
  let _ : Nonempty S := ⟨R.root⟩
  exact D.matching.realize R.family

end BK9.V3.Slots.Displays
