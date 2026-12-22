import Branch.Fan

/-! From the exchange comparison to a stable set of transferable vertices on every optimal mark. -/
open Finset
namespace BK9.Branch
open Hyper
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)} {T P : Finset V} {x y h : V}

variable {X Y Z R A B : Finset V} {a b c u v w t z : V}

namespace Base
variable {D : Base E} {e g : Finset V}

namespace Plan
variable {p : D.Plan}


def Marked (p : D.Plan) (X : Finset V) (a b : V) := ∃ A B, p.Hit X a b A B

theorem motion (p : D.Plan) : Motion p p.Marked := by
  constructor
  · rintro X a b ⟨A,B,h⟩
    exact ⟨_,_,h.rev⟩
  · rintro X a b ⟨A,B,h⟩
    exact ⟨h.good,h.left,h.right,h.rail⟩
  rintro X a b ⟨A,B,h⟩ n
  obtain ⟨t,v,_,r⟩ := h.right.2.2.resolve_left n
  have no := h.rev.triangle v r
  obtain ⟨C,F,q,_,bn,tn,cont,i,j⟩ := h.rev.ordinary v r
  have at' : a ≠ t := fun e => h.left.1 (e ▸ v)
  obtain ⟨U,W,l,k⟩ : ∃ U W, D.Tight (shift X b t) t U W ∧
      D.billed (shift X b t) U W ⊆ D.billed X ((insert a A).erase b) B := by
    rcases q.choose with y|y
    · exact ⟨C,F,y,i⟩
    exact ⟨F,C,y,j⟩
  obtain ⟨c,cm,s,w,d⟩ := cont _ _ l k
  have bc : b ≠ c := by
    intro eq
    subst c
    obtain ⟨g,m,u⟩ := mem_verts.mp (mem_erase.mp (l.sp.2.1 ▸ mem_union_left W cm)).2
    exact (mem_sdiff.mp ((mem_inside.mp m).2 u)).2 (mem_shift.mpr (Or.inl rfl))
  rw [pair_comm b a] at w d
  exact ⟨t,c,⟨h.rail,r,s,bn,tn,at',bc⟩,v,no,w,fun e => ⟨U,W,d e⟩⟩

theorem First.rail (h : p.First x y) : Rail E x y := by
  obtain ⟨_,l⟩ := h
  exact l.rail

variable {i : V}

def Side (p : D.Plan) (X A : Finset V) (i : V) :=
  ∃ j ∈ A, D.Eligible X j ∧ p.First i j

def Plain (p : D.Plan) (X A B : Finset V) (i : V) :=
  ¬ D.Eligible X i ∨ (hdeg (rest E X) i = 4 ∧ p.Side X A i ∧ p.Side X B i)

theorem Plain.rev (l : p.Plain X A B i) : p.Plain X B A i := by
  rcases l with h|⟨d,u,v⟩
  · exact Or.inl h
  exact Or.inr ⟨d,v,u⟩

theorem Plain.deg (l : p.Plain X A B i) (q : D.Good X) (m : Rem (rest E X) 4 i) :
    hdeg (rest E X) i = 4 := by
  rcases l with h|h
  · have := q.deg m
    have := q.four.four_le m
    by_contra n
    exact h (q.eligible m (by omega))
  exact h.1

theorem Plain.remove (l : p.Plain X (insert x A) B x) (ds : Disjoint (insert x A) B) (u) :
    p.Side X (insert x A) u ↔ p.Side X A u := by
  refine ⟨?_,?_⟩
  · rintro ⟨i,k,e,f⟩
    rcases mem_insert.mp k with z|k
    · subst i
      obtain ⟨_,⟨v,s,h,i⟩,w,o,_,j⟩ := l.resolve_left (not_not.mpr e)
      have d : v ≠ w := fun eq => disjoint_left.mp ds s (eq ▸ o)
      by_cases a : u = v
      · subst u
        exact False.elim (f.oneWay i)
      have b := Rail.eq D.M.chain i.rail f.rail.rev j.rail (Ne.symm a) d
      subst u
      exact False.elim (f.oneWay j)
    exact ⟨i,k,e,f⟩
  rintro ⟨i,k,e,f⟩
  exact ⟨i,mem_insert_of_mem k,e,f⟩

theorem Hit.plain (h : p.Hit X x y A B) (f : p.First x y) :
    p.Plain X (insert x A) B x := by
  have d := h.low f
  refine Or.inr ⟨d,⟨y,mem_insert_of_mem h.mem,h.right,f⟩,?_⟩
  have c := h.owed.trans (h.toBest.other d).1
  have l : (D.near X x B A).Nonempty := by
    by_contra n
    rw [p.due_empty n] at c
    exact (p.positive _ _).not_ge c
  obtain ⟨e,m⟩ := l
  have n := disjoint_left.mp h.sp.2.2.1 h.mem
  rw [p.due_one h.toPrime.rev m h.rail n,f.cost] at c
  obtain ⟨i,k,r,_,t,rfl⟩ := (near_iff h.toPrime.rev).mp m
  obtain ⟨_,b⟩ := f
  rcases p.incident b.link.1 i with j|j
  · exact ⟨i,k,t,j⟩
  have := p.positive x i
  omega

theorem Hit.either [Fintype V] (h : p.Hit X x y A B) :
    p.Plain X (insert x A) B x ∨ p.Plain X (insert x A) B y := by
  rcases (motion p).first (show p.Marked X x y from ⟨_,_,h⟩) with f|f
  · exact Or.inl (h.plain f)
  have t := h.rev.plain f
  rw [insert_erase (mem_insert_of_mem h.mem)] at t
  exact Or.inr t

end Plan
end Base
end BK9.Branch
