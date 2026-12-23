import TerminalLabel
import Partition.JointRules

/-! # XIII. Relating the simultaneous family to actual joint maxima

The restricted state (state s) still has its old declaration set D.
The full H is used for gains and the reduced H is used for witnesses.
-/
namespace BK9.V3.Slots
open Finset SimpleGraph HighLabels BK9.V3.Partition
variable {A N : Type*} {V : Type} [DecidableEq V] [Fintype V]
    {F : Restriction A N V} {G J : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel J.Adj]
    {s t : A} {S T R : Finset V} {P : Finset (Finset V)}
    {x y u : V} {X Y : N} {M : MovingFamily G F}

structure JointFamily (M : MovingFamily G F) where
  p : Position V
  D : Finset V
  reference : Lift V
  state : A → Lift V
  joint : ∀ s, Joint G p D reference (state s)
  side : ∀ s, F.H s = (state s).state.H
  old : ∀ n, F.family.pool n ⊆ reference.state.B
  clean : ∀ {s J S P}, M.occurs s J S P → Disjoint S D
  frozen : ∀ s t, (state s).state.right = (state t).state.right
  books : ∀ {s J S P}, M.occurs s J S P → ∀ R ∈ P, ∃ i z, (state s).state.right i = some (R,z)
  candidate_off : ∀ n s x, x ∈ F.family.pool n → Off (state s).state.right x

namespace JointFamily
variable (q : JointFamily M) (m : Reverse.Minimum G)
include q

theorem actual (occ : M.occurs s J S P) :
    Witness G ((q.state s).state.H \ q.D) J S := by
  have w := (M.inputs occ).witness
  exact ⟨fun _ h => mem_sdiff.mpr ⟨q.side s ▸ w.sub h,disjoint_left.mp (q.clean occ) h⟩,
    w.edges,w.critical⟩

omit [DecidableRel J.Adj] in
theorem full (occ : M.occurs s J S P) : Witness G (q.state s).state.H J S := by
  rw [← q.side]
  classical
  exact (M.inputs occ).witness

include m
omit [DecidableRel J.Adj] in
theorem primary (s) : Primary G (F.H s) (q.state s).state.B := by
  rw [q.side]
  exact ((q.joint s).stage.tied.stable m).primary.flip

omit [DecidableRel J.Adj] in
theorem well (s) : Well G (F.H s) (q.state s).state.right := by
  rw [q.side]
  exact ((q.joint s).stage.tied.stable m).right

omit [DecidableRel J.Adj] in
theorem fixed_labels : FixedLabels M := by
  intro s t J I S W P Q A B a b hA hB
  obtain ⟨i,z,first⟩ := q.books a _ hA
  obtain ⟨j,w,second⟩ := q.books b _ hB
  rw [← q.frozen s t] at second
  by_cases eq : i = j
  · subst j
    rw [first] at second
    exact .inl (Prod.mk.inj (Option.some.inj second)).1
  exact .inr ((q.well m s).apart _ _ _ _ _ _ first second eq)

omit [DecidableRel J.Adj] in
theorem label_gain (occ : M.occurs t J S P) (label : R ∈ P)
    (sub : T ⊆ R) (size : T.card = 3) (gain : ∀ v ∈ T, GainFive G (F.H s) v) : False := by
  obtain ⟨i,z,h⟩ := q.books occ _ label
  rw [q.frozen t s] at h
  exact ((q.well m s).label _ _ _ h).no_three_gain m (q.primary m s)
    (by rw [q.side]; exact (q.joint s).stage.tied.filled.flip) sub size gain

end JointFamily
end BK9.V3.Slots
