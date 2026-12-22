import BlockedThirteen

/-! # The high pairs are all terminal, except in the blocked thirteen -/

namespace BK9.V3
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [dec : DecidableRel G.Adj] {S T Z : Finset V} {x y : V}
    {t : V → Finset V} {m : V → V}

/-- All the highs are paired in a single disjoint terminal family. -/
def AllTerminal (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :=
  ∃ Z t m, TerminalFamily G S Z t m ∧
    ∀ u, HighAt G S u → ∃ z ∈ Z, markRep Z m z u

namespace LowTriangle
variable [DecidableRel (reduced G S T x y).Adj]
    (d : LowTriangle G S T x y) (h : CriticalOn G S) (cap : ∀ u ∈ S, degIn G S u ≤ 5)
    (f : TerminalFamily (reduced G S T x y) (insert x (rest S T x y)) Z t m)
    (cover : ∀ u, HighAt (reduced G S T x y) (insert x (rest S T x y)) u →
      ∃ z ∈ Z, markRep Z m z u)
    (avoid : ∀ z ∈ Z, x ∉ t z)
include d h cap f avoid

theorem unaffected (z) (hz : z ∈ Z) :
    display (t z) z (m z) ⊆ rest S T x y := by
  classical
  have dz := f.terminal _ hz
  obtain ⟨a,b⟩ := dz.tip_high (d.critical h) (d.cap h cap)
  have ar := ((d.reduced_high h cap).mp a).1
  have br := ((d.reduced_high h cap).mp b).1
  refine insert_subset ar (insert_subset br ?_)
  intro u hu
  exact (mem_insert.mp (mem_filter.mp (dz.low hu)).1).resolve_left
    fun eq => avoid _ hz (eq ▸ hu)

include cover in
theorem add_terminal : AllTerminal G S := by
  have keep := d.unaffected h cap f avoid
  have out : x ∉ Z := by
    intro hx
    exact (d.reverse_join h).x_out (keep _ hx (mem_insert_self ..))
  let t' (z : V) := if z = x then T else t z
  let m' (z : V) := if z = x then y else m z
  have apart (z) (hz : z ∈ Z) : Disjoint (display T x y) (display (t z) z (m z)) := by
    exact Finset.disjoint_left.mpr fun _ hq h' => (mem_sdiff.mp (keep z hz h')).2 hq
  have ne {z} (hz : z ∈ Z) : z ≠ x := fun eq => out (eq ▸ hz)
  refine ⟨insert x Z,t',m',⟨?_,?_⟩,?_⟩
  · intro z hz
    rcases mem_insert.mp hz with rfl | old
    · simpa only [t',m',↓reduceIte] using d
    · simp only [t',m',ne old,↓reduceIte]
      have inc := keep _ old
      exact (d.other_terminal h (inc (mem_insert_self ..))
        (inc (mem_insert_of_mem (mem_insert_self ..)))
        (fun _ hv => inc (mem_insert_of_mem (mem_insert_of_mem hv)))).mpr (f.terminal _ old)
  · intro u hu v hv diff
    rcases mem_insert.mp hu with rfl | ou <;> rcases mem_insert.mp hv with rfl | ov
    · exact (diff rfl).elim
    · simpa only [t',m',ne ov,↓reduceIte] using apart _ ov
    · simpa only [t',m',ne ou,↓reduceIte] using (apart _ ou).symm
    · simpa only [t',m',ne ou,ne ov,↓reduceIte] using f.disjoint _ ou _ ov diff
  · intro u hu
    rcases d.high_cases hu with rfl | rfl | ur
    · exact ⟨_,mem_insert_self ..,.inl rfl⟩
    · exact ⟨_,mem_insert_self ..,.inr ⟨mem_insert_self ..,by simp [m']⟩⟩
    · obtain ⟨z,hz,rep⟩ := cover _ ((d.reduced_high h cap).mpr ⟨ur,hu⟩)
      refine ⟨z,mem_insert_of_mem hz,rep.imp_right fun a => ⟨mem_insert_of_mem hz,?_⟩⟩
      simp only [m',ne hz,↓reduceIte,a.2]

end LowTriangle

theorem LowSplitOn.all_or_blocked [Finite V] (l : LowSplitOn G S) (c : HighClusters G S) :
    AllTerminal G S ∨ (S.card = 13 ∧ Blocked G S) := by
  classical
  revert dec
  induction l with
  | five size cl =>
    intro _ _
    left
    refine ⟨∅,fun _ => ∅,id,⟨by simp,by simp⟩,?_⟩
    intro u hu
    have := cl.degIn_add_one hu.1
    have := hu.2
    omega
  | @split G S T x y inst d h cap child ih =>
    intro de cl
    have same : de = inst := Subsingleton.elim _ _
    subst de
    rcases ih (d.cluster_reduce h cap cl) with ⟨Z,t,m,f,cover⟩ | ⟨_,blocked⟩
    · by_cases avoid : ∀ z ∈ Z, x ∉ t z
      · exact .inl (d.add_terminal h cap f cover avoid)
      push Not at avoid
      obtain ⟨z,hz,xt⟩ := avoid
      exact .inr (d.split_triangle h cap cl child (f.terminal _ hz) xt)
    · have low := (d.degrees h (cap _ d.hx) (cap _ d.hy)).2.2.2.2.1
      exact (blocked _ (mem_filter.mpr ⟨mem_insert_self ..,low⟩) (d.split_closed h cap cl)).elim

end BK9.V3
