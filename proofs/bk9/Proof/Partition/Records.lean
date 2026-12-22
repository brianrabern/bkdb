import Partition.Large

/-! # A353 v2 IV §§3–4. Indexed labels with records -/

namespace BK9.V3.Partition

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {B H Q P R : Finset V} {x y w : V}

/-- Each active index holds a label and its recorded completion. -/
abbrev Book (V : Type) := V → Option (Finset V × V)

structure Recorded (G : SimpleGraph V) (B Q : Finset V) (w : V) : Prop where
  sub : Q ⊆ B
  four : G.IsNClique 4 Q
  record : Completes G Q w
  small : ¬ Large G w

structure Well (G : SimpleGraph V) (B : Finset V) (F : Book V) : Prop where
  label : ∀ i Q w, F i = some (Q,w) → Recorded G B Q w
  apart : ∀ i j Q R w z, F i = some (Q,w) → F j = some (R,z) → i ≠ j → Disjoint Q R

/-- The full union of the occupants and all their possible completions. -/
def support (G : SimpleGraph V) (Q : Finset V) : Set V :=
  {v | v ∈ Q ∨ Completes G Q v}

theorem Recorded.nonlarge (r : Recorded G B Q w) (m : Reverse.Minimum G)
    (xq : x ∈ Q) : ¬ Large G x :=
  fun large => r.small (large.five m (r.four.insert r.record) (mem_insert_of_mem xq)
    (mem_insert_self _ _))

theorem Recorded.completion_small (r : Recorded G B Q w) (m : Reverse.Minimum G)
    (hit : Completes G Q x) : ¬ Large G x := by
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < Q.card by rw [r.four.card_eq]; decide)
  exact fun large => r.nonlarge m hv (large.five m (r.four.insert hit)
    (mem_insert_self _ _) (mem_insert_of_mem hv))

/-- Omit y after adding x. Every touched label gains x and records y. -/
def revise (F : Book V) (x y : V) : Book V := fun i =>
  (F i).map fun r =>
    if y ∈ r.1 then ((insert x r.1).erase y, y) else r

variable {F : Book V}

omit [DecidableEq V] [Fintype V] [DecidableRel G.Adj] in
theorem Well.off (well : Well G B F) (sub : B ⊆ H) : Well G H F := by
  refine ⟨?_, well.apart⟩
  intro i Q w h
  have old := well.label i Q w h
  exact { old with sub := old.sub.trans sub }

omit [Fintype V] [DecidableRel G.Adj] in
theorem Well.erase (well : Well G B F)
    (off : ∀ i Q w, F i = some (Q,w) → x ∉ Q) : Well G (B.erase x) F := by
  refine ⟨?_, well.apart⟩
  intro i Q w h
  have old := well.label i Q w h
  have sub : Q ⊆ B.erase x := fun _ hv =>
    mem_erase.mpr ⟨fun eq => off i Q w h (eq ▸ hv), old.sub hv⟩
  exact { old with sub := sub }

omit [Fintype V] [DecidableRel G.Adj] in
theorem Well.revise_apart (well : Well G B F) (hx : x ∉ B)
    (i j : V) (Q R : Finset V) (w z : V)
    (hi : revise F x y i = some (Q,w)) (hj : revise F x y j = some (R,z))
    (ne : i ≠ j) : Disjoint Q R := by
  obtain ⟨⟨A,a⟩, ha, eq⟩ := Option.map_eq_some_iff.mp hi
  obtain ⟨⟨D,d⟩, hd, eq'⟩ := Option.map_eq_some_iff.mp hj
  have sep := well.apart i j A D a d ha hd ne
  have xa : x ∉ A := fun hit => hx ((well.label _ _ _ ha).sub hit)
  have xd : x ∉ D := fun hit => hx ((well.label _ _ _ hd).sub hit)
  simp only at eq eq'
  split at eq <;> split at eq' <;> cases eq <;> cases eq'
  · exact (disjoint_left.mp sep ‹_› ‹_›).elim
  · exact (disjoint_insert_left.mpr ⟨xd,sep⟩).mono_left (erase_subset _ _)
  · exact (disjoint_insert_right.mpr ⟨xa,sep⟩).mono_right (erase_subset _ _)
  exact sep

theorem Primary.revise (h : Primary G B H) (m : Reverse.Minimum G)
    (well : Well G B F) (hx : Hole B H x) (no : ¬ Free G (insert x B))
    (ok : Free G ((insert x B).erase y)) (eq : cost G ((insert x B).erase y) = cost G B)
    (allow : ∀ Q ⊆ insert x B, G.IsNClique 5 Q → Permitted G Q y) :
    Well G ((insert x B).erase y) (Partition.revise F x y) ∧
    ∀ i Q w, F i = some (Q,w) → ∃ R z, Partition.revise F x y i = some (R,z) ∧
      support G R ⊆ support G Q := by
  have change (i : V) (A : Finset V) (a : V) (ha : F i = some (A,a)) :
      ∃ R z, Partition.revise F x y i = some (R,z) ∧
        Recorded G ((insert x B).erase y) R z ∧ support G R ⊆ support G A := by
    have old := well.label _ _ _ ha
    by_cases hy : y ∈ A
    · have hit := h.replaces m hx no ok eq old.sub old.four hy old.record
      have five := old.four.insert hit
      have mem : y ∈ insert x A := mem_insert_of_mem hy
      have sub := insert_subset_insert x old.sub
      refine ⟨(insert x A).erase y, y, by simp [Partition.revise, ha, hy],
        ⟨erase_subset_erase _ sub, five.erase_of_mem mem, ?_, old.nonlarge m hy⟩, ?_⟩
      · exact fun v hv => five.isClique mem (mem_erase.mp hv).2 (mem_erase.mp hv).1.symm
      intro w hw
      have shrink := (allow _ sub five).shrink (x := x) five hw
      rwa [erase_insert hit.outside] at shrink
    have sub : A ⊆ (insert x B).erase y := fun _ hv =>
      mem_erase.mpr ⟨fun e => hy (e ▸ hv), mem_insert_of_mem (old.sub hv)⟩
    exact ⟨A, a, by simp [Partition.revise, ha, hy], {old with sub := sub}, Set.Subset.rfl⟩
  refine ⟨⟨?_, well.revise_apart hx.1⟩, ?_⟩
  · intro i Q w hi
    obtain ⟨⟨A,a⟩, ha, _⟩ := Option.map_eq_some_iff.mp hi
    obtain ⟨R,z,hr,valid,_⟩ := change _ _ _ ha
    rw [hi] at hr
    cases hr
    exact valid
  intro i Q w hi
  obtain ⟨R,z,hr,_,shrink⟩ := change i Q w hi
  exact ⟨R,z,hr,shrink⟩

end BK9.V3.Partition
