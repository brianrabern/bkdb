import MarkedSide

/-! # Candidate counts at the marked thirteen, XV §§5.1–5.2 -/

namespace BK9.V3.Slots.MarkedSide
open Finset SimpleGraph HighLabels BK9.V3.Partition Displays.WitnessPlacement
open scoped Classical
variable {A N V : Type*} [DecidableEq V] [Fintype V]
    {F : Restriction A N V} {G J : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel J.Adj]
    {s : A} {S U T : Finset V} {P : Finset (Finset V)}
    {p y x z a b c i : V} {X Z n : N} {M : MovingFamily G F}
    (f : MarkedSide M s J S P U T p y x z a b c X Z)
include f

theorem cX (cx : c ∈ F.family.pool X) : c ∈ F.family.occupied s X :=
  mem_inter.mpr ⟨cx,(M.positions f.occurs).inside (mem_filter.mp f.shape.c_low).1⟩

theorem aZ (az : a ∈ F.family.pool Z) : a ∈ F.family.occupied s Z :=
  mem_inter.mpr ⟨az,(M.positions f.occurs).inside (mem_filter.mp f.shape.a_low).1⟩

theorem xa_if_c (cx : c ∈ F.family.pool X) : J.Adj x c := by
  have w := (M.inputs f.occurs).witness
  have ne := (f.shape.low_ne (by simp : c ∈ ({a,b,c} : Finset V)) f.shape.dx.1).symm
  exact ((M.positions f.occurs).touch f.shape.dx f.left.2 (in_carrier cx)
    (w.sub (mem_filter.mp f.shape.c_low).1) ne).2

theorem za_if_a (az : a ∈ F.family.pool Z) : J.Adj z a :=
  ((M.positions f.occurs).touch f.shape.dz f.right.2 (in_carrier az)
    (mem_inter.mp (f.aZ az)).2 f.shape.right_ne.symm).2

theorem c_fixed (sep : CandidateSeparation G F) (az : a ∈ F.family.pool Z) :
    ∀ n, c ∉ F.family.pool n := by
  intro k ck
  have eq := f.member_c ck
  subst k
  exact f.diff (sep (f.cX ck) (f.aZ az) ((M.inputs f.occurs).witness.edges f.shape.ac_adj.symm))

theorem a_fixed (sep : CandidateSeparation G F) (cx : c ∈ F.family.pool X) :
    ∀ n, a ∉ F.family.pool n := by
  intro k ak
  have eq := f.member_a ak
  subst k
  exact f.c_fixed sep ak X cx

theorem z_one (na : a ∉ F.family.pool Z) (nb : b ∉ F.family.pool Z) :
    F.family.occupancy Z = 1 := by
  have eq : F.family.occupied s Z = {z} := by
    apply Subset.antisymm _ (singleton_subset_iff.mpr (F.family.high_mem _ _ _ f.right))
    intro i hi
    have mem := f.candidates_Z hi
    simp only [mem_insert,mem_singleton] at mem
    exact mem_singleton.mpr (mem.resolve_right (fun k =>
      k.elim (fun e => na (e ▸ F.family.within s Z hi)) (fun e => nb (e ▸ F.family.within s Z hi))))
  rw [← F.family.size s,eq,card_singleton]

theorem x_full (cx : c ∈ F.family.pool X) : F.family.occupancy X = 3 := by
  have eq : F.family.occupied s X = {x,y,c} := Subset.antisymm f.candidates_X
    (insert_subset (F.family.high_mem _ _ _ f.left)
      (insert_subset (F.family.high_mem _ _ _ f.mate) (singleton_subset_iff.mpr (f.cX cx))))
  rw [← F.family.size s,eq,card_eq_three.mpr ⟨_,_,_,f.shape.left.ne,
    (f.xa_if_c cx).ne,f.shape.yc.ne,rfl⟩]

theorem x_pair (out : c ∉ F.family.pool X) : F.family.occupied s X = {x,y} := by
  apply Subset.antisymm _ (insert_subset (F.family.high_mem _ _ _ f.left)
    (singleton_subset_iff.mpr (F.family.high_mem _ _ _ f.mate)))
  intro i hi
  have mem := f.candidates_X hi
  simp only [mem_insert,mem_singleton] at mem ⊢
  exact mem.imp_right fun m => m.resolve_right (fun e => out (e ▸ F.family.within s X hi))

end BK9.V3.Slots.MarkedSide
