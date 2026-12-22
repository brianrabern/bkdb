import Branch.Weak

/-! Minimize the number of internal edges over the whole exchange family. Transport of splits allows vertices to become isolated after an exchange. -/
open Finset
namespace BK9.Branch
open Hyper
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)} {T P : Finset V} {x y h : V}

variable {X Y Z R A B : Finset V} {a b c u v w t z : V}

namespace Base
variable {D : Base E} {e g : Finset V}

variable {C F : Finset V}

theorem Good.four (q : D.Good X) : Four (rest E X) :=
  ⟨D.M.wf.mono (inside_subset ..),q.nc,fun _ h => q.deg h⟩

structure Prime (D : Base E) (X : Finset V) (x : V) (A B : Finset V) : Prop where
  good : D.Good X
  sp : Split (rest E X) x A B
  best : ∀ Y, D.Good Y → ∀ t C F, Split (rest E Y) t C F →
    scost (rest E X) A B ≤ scost (rest E Y) C F

structure Tight (D : Base E) (X : Finset V) (x : V) (A B : Finset V) : Prop extends Prime D X x A B where
  deg : hdeg (inside (rest E X) (insert x A)) x = 2

theorem Prime.opt (q : D.Prime X x A B) : OptSplit (rest E X) x A B :=
  ⟨q.sp,q.best _ q.good⟩

theorem Prime.rev (q : D.Prime X x A B) : D.Prime X x B A :=
  ⟨q.good,q.sp.symm,by rw [scost_comm]; exact q.best⟩

theorem Prime.choose (q : D.Prime X x A B) : D.Tight X x A B ∨ D.Tight X x B A := by
  have f := q.good.four
  have l := q.sp.two_le_side f.wf f.ncol
  have r := q.sp.symm.two_le_side f.wf f.ncol
  have d := q.sp.side_add_le f.wf
  have u := q.good.deg q.sp.rem
  by_cases h : hdeg (inside (rest E X) (insert x A)) x = 2
  · exact Or.inl ⟨q,h⟩
  exact Or.inr ⟨q.rev,by omega⟩

theorem tight_exists (D : Base E) : ∃ X x A B, D.Tight X x A B := by
  classical
  let P (n : ℕ) := ∃ X, D.Good X ∧ ∃ x A B, Split (rest E X) x A B ∧ scost (rest E X) A B = n
  have h : ∃ n, P n := by
    obtain ⟨_,m⟩ := D.first.hole
    obtain ⟨i,a,b,l⟩ := exists_optSplit D.first.four.wf D.first.nc m
    exact ⟨_,_,D.first,i,a,b,l.1,rfl⟩
  obtain ⟨X,q,x,A,B,s,e⟩ := Nat.find_spec h
  have u : D.Prime X x A B := ⟨q,s,fun Y k t C F f =>
    e.le.trans (Nat.find_min' h ⟨Y,k,t,C,F,f,rfl⟩)⟩
  rcases u.choose with l|l
  · exact ⟨_,_,_,_,l⟩
  exact ⟨_,_,_,_,l⟩

theorem Tight.move (q : D.Tight X x A B) (m : u ∈ smark (rest E X) x A) :
    D.Tight X u ((insert x A).erase u) B := by
  have t := q.good.four.move_smark q.opt q.deg m
  exact ⟨⟨q.good,t.1,fun Y g i a b s => (t.2 _ _ _ q.sp).trans (q.best _ g i a b s)⟩,
    tight_move q.good.four q.opt q.deg m⟩

theorem Tight.flip (q : D.Tight X x A B) (d : hdeg (rest E X) x = 4) : D.Tight X x B A :=
  ⟨q.toPrime.rev,q.good.four.tight (show LowSplit (rest E X) x B A from ⟨q.opt.symm,d⟩)⟩

theorem Tight.close (q : D.Tight X x A B) (a : OAdj E x y) (n : y ∉ X) (m : y ∈ A) :
    y ∈ smark (rest E X) x A := by
  have r : ({x,y} : Finset V) ∈ rest E X := mem_inside.mpr
    ⟨a.2,pair_sub (q.good.mem q.sp.rem) (mem_sdiff.mpr ⟨subset_verts a.2 (by simp),n⟩)⟩
  exact smark_closed q.good.four q.opt q.deg r (pair_sub (mem_insert_self ..) (mem_insert_of_mem m))
    (by simp : x ∈ _) (self_mem_smark q.good.four q.opt) (by simp)

theorem deletion (_u : x ∉ X) (v : t ∈ X) :
    del (rest E (shift X x t)) t = del (rest E X) x := by
  unfold rest
  rw [del_inside,del_inside]
  congr 1
  ext i
  simp only [mem_erase,mem_sdiff,mem_shift]
  by_cases e : i = t
  · subst i
    simp [v]
  by_cases l : i = x
  · subst i
    simp
  simp [e,l]

theorem transport {I J : Finset (Finset V)} (s : Split I x A B) (m : t ∈ verts J)
    (eq : del J t = del I x) :
    ∃ C F, Split J t C F ∧ inside J C = inside I A ∧ inside J F = inside I B := by
  let U := (verts J).erase t
  let C := U ∩ A
  let F := U \ A
  have h (e) (l : e ∈ J) (z : e ⊆ U) : e ∈ I ∧ e ⊆ A ∪ B := by
    have k : e ∈ del I x := eq ▸ (mem_del.mpr ⟨l,fun a => (mem_erase.mp (z a)).1 rfl⟩ : e ∈ del J t)
    obtain ⟨i,j⟩ := mem_del.mp k
    rw [s.2.1]
    exact ⟨i,fun _ a => mem_erase.mpr ⟨fun d => j (d ▸ a),subset_verts i a⟩⟩
  have g (e) (l : e ∈ I) (z : e ⊆ A ∪ B) : e ∈ J ∧ e ⊆ U := by
    rw [s.2.1] at z
    have k : e ∈ del J t := by rw [eq]; exact mem_del.mpr ⟨l,fun a => (mem_erase.mp (z a)).1 rfl⟩
    obtain ⟨i,j⟩ := mem_del.mp k
    exact ⟨i,fun _ a => mem_erase.mpr ⟨fun d => j (d ▸ a),subset_verts i a⟩⟩
  have i : inside J C = inside I A := by
    ext e
    rw [mem_inside,mem_inside]
    constructor
    · rintro ⟨l,z⟩
      exact ⟨(h _ l (z.trans inter_subset_left)).1,z.trans inter_subset_right⟩
    rintro ⟨l,z⟩
    obtain ⟨j,k⟩ := g _ l (z.trans subset_union_left)
    exact ⟨j,subset_inter k z⟩
  have j : inside J F = inside I B := by
    ext e
    rw [mem_inside,mem_inside]
    constructor
    · rintro ⟨l,z⟩
      obtain ⟨j,k⟩ := h _ l (z.trans sdiff_subset)
      exact ⟨j,fun _ a => (mem_union.mp (k a)).resolve_left (mem_sdiff.mp (z a)).2⟩
    rintro ⟨l,z⟩
    obtain ⟨j,k⟩ := g _ l (z.trans subset_union_right)
    exact ⟨j,fun _ a => mem_sdiff.mpr ⟨k a,disjoint_right.mp s.2.2.1 (z a)⟩⟩
  refine ⟨C,F,⟨m,?_,?_,i.symm ▸ s.2.2.2.1,j.symm ▸ s.2.2.2.2⟩,i,j⟩
  · change U ∩ A ∪ U \ A = U
    grind
  exact disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 (mem_inter.mp a).2

theorem Prime.shifted (q : D.Prime X x A B) (n : t ∈ X) (y : D.Good (shift X x t)) :
    ∃ C F, D.Prime (shift X x t) t C F ∧
      inside (rest E (shift X x t)) C = inside (rest E X) A ∧
      inside (rest E (shift X x t)) F = inside (rest E X) B := by
  have eq := deletion (E := E) (mem_sdiff.mp (q.good.mem q.sp.rem)).2 n
  have r : Rem (rest E (shift X x t)) 4 t := by unfold Rem; rw [eq]; exact q.sp.rem
  have m := hdeg_pos_iff.mp (show 0 < hdeg (rest E (shift X x t)) t from
    lt_of_lt_of_le (by decide) (y.four.four_le r))
  obtain ⟨C,F,s,i,j⟩ := transport q.sp m eq
  refine ⟨C,F,⟨y,s,?_⟩,i,j⟩
  unfold scost
  rw [i,j]
  exact q.best

end Base
end BK9.Branch
