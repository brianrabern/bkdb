import Partition.Trace

/-! # A353 v2 V §4. Six-clique supports are permanent -/

namespace BK9.V3.Partition
open Finset

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {A B Q R K : Finset V} {i j w x z : V}
  {F : Book V} {p q : Position V}

omit [DecidableEq V] [DecidableRel G.Adj] [Fintype V] in
theorem occupants (Q : Finset V) : (Q : Set V) ⊆ support G Q := fun _ h => Or.inl h

omit [DecidableEq V] [DecidableRel G.Adj] [Fintype V] in
theorem clique_support {n : ℕ} (k : G.IsNClique n K) (sub : Q ⊆ K) :
    (K : Set V) ⊆ support G Q := by
  intro u hu
  by_cases mem : u ∈ Q
  · exact .inl mem
  exact .inr fun _ hv => k.isClique hu (sub hv) (fun e => mem (e.symm ▸ hv))

omit [DecidableRel G.Adj] [Fintype V] in
theorem Sole.support_eq (a : Sole G Q w) : support G Q = (↑(insert w Q) : Set V) := by
  ext u
  change (u ∈ Q ∨ Completes G Q u) ↔ u ∈ insert w Q
  constructor
  · rintro (mem | hit)
    · exact mem_insert_of_mem mem
    exact mem_insert.mpr (.inl (a.2 _ hit))
  intro mem
  rcases mem_insert.mp mem with rfl | h
  · exact .inr a.1
  exact .inl h

omit [DecidableRel G.Adj] [Fintype V] in
theorem Sole.not_six (a : Sole G Q w) (four : G.IsNClique 4 Q)
    (k : G.IsNClique 6 K) : support G Q ≠ (K : Set V) := by
  rw [a.support_eq]
  intro eq
  have key := coe_injective eq
  have size := (four.insert a.1).card_eq
  rw [key,k.card_eq] at size
  contradiction

/-- A particular labelled index with a support equal to a six-clique. -/
structure SixAt (G : SimpleGraph V) (F : Book V) (i : V) (K : Finset V) : Prop where
  six : G.IsNClique 6 K
  data : ∃ Q z, F i = some (Q,z) ∧ support G Q = (K : Set V)

omit [DecidableEq V] [DecidableRel G.Adj] [Fintype V] in
theorem SixAt.eq (a : SixAt G F i K) (old : F i = some (Q,z)) :
    support G Q = (K : Set V) := by
  obtain ⟨R,u,mem,eq⟩ := a.data
  rw [mem] at old
  cases old
  exact eq

omit [DecidableRel G.Adj] [Fintype V] in
theorem SixAt.contains (a : SixAt G F i K) (well : Well G B F) (free : Free G B)
    (old : F i = some (Q,z)) (xb : x ∈ B) (xk : x ∈ K) : x ∈ Q := by
  have mem : x ∈ support G Q := by rw [a.eq old]; exact xk
  have label := well.label _ _ _ old
  exact mem.resolve_right fun hit => free _ (insert_subset xb label.sub) (label.four.insert hit)

omit [DecidableRel G.Adj] [Fintype V] in
theorem SixAt.label_eq (a : SixAt G F i K) (well : Well G B F) (free : Free G B)
    (mem : F j = some (R,z)) (xr : x ∈ R) (xk : x ∈ K) :
    support G R = (K : Set V) := by
  obtain ⟨Q,u,old,eq⟩ := a.data
  have xq := a.contains well free old ((well.label _ _ _ mem).sub xr) xk
  exact (well.same old mem xq xr).2 ▸ eq

theorem SixAt.next (a : SixAt G p.left i K) (m : Reverse.Minimum G)
    (h : Good G p) (step : Move G p q) : SixAt G q.left i K := by
  obtain ⟨Q,z,old,eq⟩ := a.data
  rcases step.trace m h i with keep | erase
  · obtain ⟨R,t,mem,sub⟩ := keep _ _ old
    rw [eq] at sub
    have inc : R ⊆ K := (occupants R).trans sub
    exact ⟨a.six,R,t,mem,Set.Subset.antisymm sub (clique_support a.six inc)⟩
  obtain ⟨x,w,s,R,j,L,b,d,_,_,_⟩ := erase
  obtain ⟨u,lab⟩ := b.labelled
  exact (Sole.not_six ⟨d.wr,fun _ hit => d.unique_left m hit⟩ d.left a.six (a.eq lab)).elim

end BK9.V3.Partition
