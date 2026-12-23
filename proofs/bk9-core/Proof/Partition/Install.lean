import Partition.Protection

/-! # A353 v2 V §§2–3. Install, erase and exchange operations on recorded labels -/

namespace BK9.V3.Partition
open Finset

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {B H Q R : Finset V} {F K : Book V} {i x y : V} {p : Position V}

/-- Register if absent, keeping all records if already present. -/
inductive Install (F : Book V) (Q : Finset V) (x : V) : V → Book V → Prop where
  | old (i z : V) (mem : F i = some (Q,z)) : Install F Q x i F
  | fresh (i : V) (free : F i = none) (new : ¬ ∃ j z, F j = some (Q,z)) :
      Install F Q x i (Function.update F i (some (Q,x)))

omit [Fintype V] [DecidableRel G.Adj] in
theorem Install.label (r : Install F Q x i K) : ∃ z, K i = some (Q,z) := by
  cases r with
  | old z mem => exact ⟨z,mem⟩
  | fresh => exact ⟨x,Function.update_self ..⟩

omit [Fintype V] [DecidableRel G.Adj] in
theorem Install.keep (r : Install F Q x i K) {j z : V} (mem : F j = some (R,z)) :
    K j = some (R,z) := by
  cases r with
  | old => exact mem
  | fresh free _ =>
    have ne : j ≠ i := by rintro rfl; rw [free] at mem; contradiction
    exact (Function.update_of_ne ne _ _).trans mem

omit [DecidableRel G.Adj] in
theorem Well.install (a : Well G B F) (out : x ∉ B) : ∃ i K, Install F Q x i K := by
  by_cases old : ∃ i z, F i = some (Q,z)
  · obtain ⟨i,z,mem⟩ := old
    exact ⟨i,F, .old i z mem⟩
  obtain ⟨i,free⟩ := a.vacant out
  exact ⟨i,_, .fresh i free old⟩

omit [Fintype V] [DecidableRel G.Adj] in
theorem Install.valid (r : Install F Q x i K) (a : Well G B F) (label : Recorded G B Q x)
    (apart : ∀ j A z, F j = some (A,z) → ¬ Disjoint A Q → A = Q) : Well G B K := by
  cases r with
  | old => exact a
  | fresh _ miss =>
    apply a.add i label
    intro j A z mem
    by_contra hit
    exact miss ⟨j,z,apart j A z mem (fun d => hit d.symm) ▸ mem⟩

theorem High.install (a : High G H x) (m : Reverse.Minimum G) (h : Primary G H B)
    (small : ¬ Large G x) (well : Well G B F) (r : Install F (anchors G B x) x i K) :
    Well G B K := by
  apply r.valid well ⟨filter_subset _ _,a.four m h,fun _ hv => (mem_anchors.mp hv).2,small⟩
  intro j A z mem hit
  obtain ⟨v,va,vp⟩ := not_disjoint_iff.mp hit
  have label := well.label _ _ _ mem
  exact h.opp_coincide m.degree_le a.mem (a.saves m h) label.sub label.four va
    (mem_anchors.mp vp).2

omit [Fintype V] [DecidableRel G.Adj] in
theorem Well.remove (a : Well G B F) (i : V) :
    Well G B (Function.update F i none) := by
  have prior (j : V) (Q : Finset V) (x : V) (h : Function.update F i none j = some (Q,x)) :
      F j = some (Q,x) := by
    by_cases eq : j = i
    · simp [eq] at h
    rwa [Function.update_of_ne eq] at h
  exact ⟨fun j Q x h => a.label _ _ _ (prior j Q x h),
    fun j k Q R x y h g => a.apart _ _ _ _ _ _ (prior j Q x h) (prior k R y g)⟩

theorem Well.exchange (a : Well G B F) (m : Reverse.Minimum G) (out : x ∉ B)
    (hit : ∀ i Q z, F i = some (Q,z) → y ∈ Q → Completes G Q x) :
    Well G ((insert x B).erase y) (revise F x y) := by
  refine ⟨?_,a.revise_apart out⟩
  intro i Q z hi
  obtain ⟨⟨A,u⟩,mem,eq⟩ := Option.map_eq_some_iff.mp hi
  have label := a.label _ _ _ mem
  simp only at eq
  split at eq <;> cases eq
  · rename_i hy
    have five := label.four.insert (hit i A u mem hy)
    have old : y ∈ insert x A := mem_insert_of_mem hy
    exact ⟨erase_subset_erase _ (insert_subset_insert x label.sub),five.erase_of_mem old,
      fun _ hv => five.isClique old (mem_erase.mp hv).2 (mem_erase.mp hv).1.symm,
      label.nonlarge m hy⟩
  rename_i off
  have sub : Q ⊆ (insert x B).erase y := fun _ hv =>
    mem_erase.mpr ⟨fun e => off (e ▸ hv),mem_insert_of_mem (label.sub hv)⟩
  exact {label with sub := sub}

theorem Filled.ready (a : Filled p.B p.H) (h : Primary G p.B p.H)
    (l : Well G p.B p.left) (r : Well G p.H p.right) : Ready G p := by
  have no (z : V) (hz : Hole p.B p.H z) := (a z).elim hz.1 hz.2
  exact ⟨⟨h,fun z hz => (no z hz).elim,l,r⟩,fun _ z b => (no z b.1).elim,
    fun _ z b => (no z b.1.flip).elim⟩

end BK9.V3.Partition
