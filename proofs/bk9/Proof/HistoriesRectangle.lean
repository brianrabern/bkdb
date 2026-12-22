import Partition.HighAlternatives

/-! A353 v2 VII §2. A rectangle carries the actual ordered exchange lists.
Only its two starting edges need come from the narrower initiation rules. -/

namespace BK9.V3.Histories
open Finset BK9.V3.Partition

abbrev Step (V : Type) := Position V → V → V → Position V → Prop
abbrev Trace (V : Type) := List (V × V)

variable {V : Type} {W U : Step V} {q r s t : Position V}
  {l k : Trace V} {x a y b u : V} {G : SimpleGraph V}

def opposite [DecidableEq V] (W : Step V) : Step V := fun q x a r => W q.flip x a r.flip

inductive Walk (W : Step V) : Position V → Trace V → Position V → Prop
  | nil (q : Position V) : Walk W q [] q
  | cons {q r s : Position V} {x a : V} {l : Trace V} : W q x a r → Walk W r l s → Walk W q ((x,a)::l) s

theorem Walk.single (h : W q x a r) : Walk W q [(x,a)] r := .cons h (.nil _)

theorem Walk.append (h : Walk W q l r) (j : Walk W r k s) : Walk W q (l ++ k) s := by
  induction h with
  | nil => exact j
  | cons step _ ih => exact .cons step (ih j)

theorem Walk.flip [DecidableEq V] (h : Walk W q l r) : Walk (opposite W) q.flip l r.flip := by
  induction h with
  | nil => exact .nil _
  | cons step _ ih => exact .cons (by simpa [opposite] using step) ih

theorem Walk.unflip [DecidableEq V] (h : Walk (opposite W) q l r) : Walk W q.flip l r.flip := by
  induction h with
  | nil => exact .nil _
  | cons step _ ih => exact .cons step ih

def Deterministic (W : Step V) : Prop := ∀ ⦃q x a r s⦄, W q x a r → W q x a s → r = s

theorem Walk.unique (h : Walk W q l r) (d : Deterministic W) (j : Walk W q l s) : r = s := by
  induction h generalizing s with
  | nil => cases j; rfl
  | cons step _ ih =>
    cases j with
    | cons step' rest =>
      cases d step step'
      exact ih rest

def Touch (l : Trace V) (u : V) : Prop := ∃ e ∈ l, u = e.1 ∨ u = e.2

@[simp] theorem touch_nil : ¬ Touch [] u := by simp [Touch]

@[simp] theorem touch_cons :
    Touch ((x,a)::l) u ↔ (u = x ∨ u = a) ∨ Touch l u := by
  simp [Touch]

variable [DecidableEq V]

def Apart (G : SimpleGraph V) (l k : Trace V) : Prop :=
  ∀ ⦃u v⦄, Touch l u → Touch k v → u ≠ v ∧ ¬ G.Adj u v

def Squares (G : SimpleGraph V) (W U : Step V) : Prop :=
  ∀ ⦃q x a r y b s⦄, W q x a r → U q y b s →
    (∀ u ∈ ({x,a} : Finset V), ∀ v ∈ ({y,b} : Finset V), u ≠ v ∧ ¬ G.Adj u v) ∧
    ∃ z, W s x a z ∧ U r y b z

omit [DecidableEq V] in
theorem Apart.cons_left (one : Apart G [(x,a)] k) (rest : Apart G l k) :
    Apart G ((x,a)::l) k := by
  intro u v h j
  rcases touch_cons.mp h with e|e
  · exact one (touch_cons.mpr (.inl e)) j
  · exact rest e j

omit [DecidableEq V] in
theorem Apart.cons_right (one : Apart G l [(y,b)]) (rest : Apart G l k) :
    Apart G l ((y,b)::k) := by
  intro u v h j
  rcases touch_cons.mp j with e|e
  · exact one h (touch_cons.mpr (.inl e))
  · exact rest h e

theorem Squares.strip (sq : Squares G W U) (h : W q x a r) (j : Walk U q k s) :
    Apart G [(x,a)] k ∧ ∃ t, W s x a t ∧ Walk U r k t := by
  induction j generalizing r with
  | nil => exact ⟨fun _ _ _ bad => (touch_nil bad).elim, _, h, .nil _⟩
  | @cons p q s y b l step _ ih =>
    obtain ⟨away,z,hz,jz⟩ := sq h step
    obtain ⟨rest,t,ht,jt⟩ := ih hz
    refine ⟨Apart.cons_right ?_ rest,t,ht,.cons jz jt⟩
    intro u v hu hv
    exact away u (by simpa using hu) v (by simpa using hv)

theorem Squares.rectangle (sq : Squares G W U) (h : Walk W q l r) (j : Walk U q k s) :
    Apart G l k ∧ ∃ t, Walk W s l t ∧ Walk U r k t := by
  induction h generalizing s with
  | nil => exact ⟨fun _ _ bad _ => (touch_nil bad).elim, _, .nil _, j⟩
  | cons step _ ih =>
    obtain ⟨one,z,hz,jz⟩ := sq.strip step j
    obtain ⟨rest,t,ht,jt⟩ := ih jz
    exact ⟨one.cons_left rest,t,.cons hz ht,jt⟩

end BK9.V3.Histories
