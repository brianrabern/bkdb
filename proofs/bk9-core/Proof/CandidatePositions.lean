import OutsideSeven

/-! # Candidate positions before selecting the plain and strong predicates -/

namespace BK9.V3.Slots
open Finset SimpleGraph HighLabels
open scoped Classical
variable {V N A : Type*} [DecidableEq V] {G J K : SimpleGraph V}
    {F : Restriction A N V} {S R T : Finset V} {P : Finset (Finset V)}
    {t : V → Finset V} {m : V → V} {s : A} {n : N} {x y u v : V}

/-- Local placement sufficient to justify the plain test, independent of
Displays and in particular of the assignment and its chosen state. -/
structure CandidatePositions (F : Restriction A N V) (s : A)
    (J : SimpleGraph V) [DecidableRel J.Adj] (S : Finset V) (P : Finset (Finset V)) : Prop where
  inside : S ⊆ F.H s
  fixed : ∀ {Q x n}, Q ∈ P → x ∈ Q → x ∉ F.family.pool n
  moving : ∀ {x}, OffHigh J S P x → ∃ n, F.family.high s n x
  same : ∀ {x y n k}, OffHigh J S P x → y ∈ S → J.Adj x y → x ∈ F.family.pool n →
    y ∈ F.family.pool k → n = k
  touch : ∀ {x y n}, OffHigh J S P x → x ∈ F.family.pool n → y ∈ (F.site n).carrier →
    y ∈ F.H s → x ≠ y → y ∈ S ∧ J.Adj x y
  lone : LoneHighContact J S P

variable [DecidableRel J.Adj] [DecidableRel K.Adj]

omit [DecidableRel K.Adj] in
theorem Displays.WitnessPlacement.positions {D : Displays G F}
    (q : D.WitnessPlacement s J S P) : CandidatePositions F s J S P :=
  ⟨q.inside,q.fixed,q.moving,q.same,q.touch,q.lone⟩

omit [DecidableRel J.Adj] [DecidableRel K.Adj] in
theorem Restriction.fixed_H (F : Restriction A N V) (none : ∀ n, x ∉ F.family.pool n)
    (s z : A) : x ∈ F.H s ↔ x ∈ F.H z := by
  have same (a : A) : x ∈ F.H F.root ↔ x ∈ F.H a := by
    induction F.reached a with
    | refl => exact Iff.rfl
    | tail _ step ih =>
      obtain ⟨n,i,j,hi,hj,eq⟩ := step
      have xi : x ≠ i := fun e => none n (e.symm ▸ (mem_inter.mp hi).1)
      have xj : x ≠ j := fun e => none n (e.symm ▸ (mem_sdiff.mp hj).1)
      rw [eq,mem_insert,mem_erase]
      simp only [ne_eq,xi,xj,not_false_eq_true,true_and,false_or,ih]
  exact (same s).symm.trans (same z)

namespace CandidatePositions
open Displays.WitnessPlacement
variable (q : CandidatePositions F s J S P) (p : ProtectedReduction J S P t m K R)
    (d : LowTriangle K R T x y)
include q p d

theorem fixed_triangle (ut : u ∈ T) (out : u ∉ protectedSet J S P) :
    ∀ k, u ∉ F.family.pool k := by
  intro k uk
  obtain ⟨hx,hy⟩ := p.tips d
  have ur := (mem_filter.mp (d.low ut)).1
  have row {z} (hz : HighAt K R z) (e : K.Adj z u) : z ∈ F.family.pool k := by
    obtain ⟨l,_,zl⟩ := q.moving (p.off hz)
    have eq := q.same (p.off hz) (p.sub ur) ((p.restore_tip ur out hz).mp e.symm).symm zl uk
    exact eq ▸ zl
  have xn := row hx (d.first _ ut)
  have yn := row hy (d.second _ ut)
  exact d.missing ((p.restore_high hx hy).mpr
    (q.touch (p.off hx) xn (in_carrier yn) (q.inside (p.sub hy.1)) d.ne).2)

end CandidatePositions
end BK9.V3.Slots
