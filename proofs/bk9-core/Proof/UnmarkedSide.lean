import NineFrame

/-! # Occupied candidates in the unmarked nine, XV §6 -/

namespace BK9.V3.Slots
open Finset SimpleGraph HighLabels BK9.V3.Partition Displays.WitnessPlacement
open scoped Classical
variable {A N V : Type*} [DecidableEq V] [Fintype V]
    {F : Restriction A N V} {G J : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel J.Adj]
    {s : A} {S T : Finset V} {x z l u r v y : V} {X Z n : N}
    {M : MovingFamily G F}

/-- Nonadjacency of all occupied candidates from distinct nodes. This
includes low rows, beyond the moving-high assertion of NodePlacement. -/
def CandidateSeparation (G : SimpleGraph V) (F : Restriction A N V) : Prop :=
  ∀ {s n k x y}, x ∈ F.family.occupied s n → y ∈ F.family.occupied s k → G.Adj x y → n = k

structure UnmarkedSide (M : MovingFamily G F) (s : A) (J : SimpleGraph V)
    [DecidableRel J.Adj] (S T : Finset V) (x z l u r v : V) (X Z : N) : Prop where
  occurs : M.occurs s J S ∅
  frame : NineFrame J S T x z l u r v
  left : x ∈ F.family.pool X
  right : z ∈ F.family.pool Z

namespace UnmarkedSide
variable (f : UnmarkedSide M s J S T x z l u r v X Z)
include f

theorem turn : UnmarkedSide M s J S T z x r v l u Z X :=
  ⟨f.occurs,f.frame.turn,f.right,f.left⟩

theorem swap_left : UnmarkedSide M s J S T x z u l r v X Z :=
  ⟨f.occurs,f.frame.swap_left,f.left,f.right⟩

theorem swap_right : UnmarkedSide M s J S T x z l u v r X Z :=
  ⟨f.occurs,f.frame.swap_right,f.left,f.right⟩

theorem pair : M.pair s x z := ⟨J,_,S,∅,T,f.occurs,f.frame.terminal⟩

theorem diff : X ≠ Z := by
  rintro rfl
  exact (M.apart f.pair).2 (M.nodes.clique _ f.left f.right f.frame.terminal.ne)

theorem moving : F.family.high s X x := by
  obtain ⟨_,h⟩ := (M.inputs f.occurs).moving ⟨(M.tips f.occurs f.frame.terminal).1,by simp⟩
  exact ⟨h.1,f.left⟩

theorem occupied : x ∈ F.family.occupied s X := F.family.high_mem _ _ _ f.moving

theorem candidates : F.family.occupied s X ⊆ {x,l,u} := by
  have q := M.positions f.occurs
  have d := f.frame.terminal
  intro a ha
  by_cases eq : x = a
  · exact mem_insert.mpr (.inl eq.symm)
  have an := F.family.within s X ha
  obtain ⟨as',xa⟩ := q.touch ⟨(M.tips f.occurs d).1,by simp⟩ f.left
    (in_carrier an) (mem_inter.mp ha).2 eq
  have al : a ∈ LowTriangle.rest S T x z := by
    apply mem_sdiff.mpr
    refine ⟨as',?_⟩
    simp only [mem_insert,not_or]
    exact ⟨Ne.symm eq,fun e => d.missing (e ▸ xa),
      fun at' => Finset.disjoint_left.mp (M.no_candidate_rows f.occurs d f.left) at' an⟩
  have mem := mem_anchors.mpr ⟨al,xa⟩
  rw [f.frame.first] at mem
  exact mem_insert_of_mem mem

theorem other_one (sep : CandidateSeparation G F)
    (hl : l ∈ F.family.occupied s X) : F.family.occupancy Z = 1 := by
  have w := (M.inputs f.occurs).witness
  have eq : F.family.occupied s Z = {z} := by
    apply Subset.antisymm _ (singleton_subset_iff.mpr f.turn.occupied)
    intro i hi
    have mem := f.turn.candidates hi
    simp only [mem_insert,mem_singleton] at mem
    rcases mem with rfl | rfl | rfl
    · exact mem_singleton_self _
    · exact (f.diff (sep hl hi (w.edges (f.frame.adjacent w.critical)))).elim
    · exact (f.diff (sep hl hi (w.edges (f.frame.swap_right.adjacent w.critical)))).elim
  rw [← F.family.size s,eq,card_singleton]

end UnmarkedSide
end BK9.V3.Slots
