import Branch.Neutral

/-! The return walk needs only a choice of two adjacent transferable vertices at each visit. Their common degree is four. The choice can be made afresh after every transfer. -/
open Finset
namespace BK9.Branch
open Hyper
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)} {T P : Finset V} {x y h : V}

variable {X Y Z R A B : Finset V} {a b c u v w t z : V}

def Guide (E : Finset (Finset V)) (L : V → Finset V → Finset V → Prop) : Prop :=
  ∀ x A B, L x A B →
    ∃ u v, u ∈ smark E x A ∧ v ∈ smark E x A ∧ Low E u ∧ Low E v ∧
      u ≠ v ∧ ({u,v} : Finset V) ∈ E ∧
      L u B ((insert x A).erase u) ∧ L v B ((insert x A).erase v)

namespace Base.Plan
variable {D : Base E} {p : D.Plan}

theorem Best.flip (h : p.Best X x A B) (m : p.Plain X (insert x A) B x) :
    p.Best X x B A := by
  apply (h.other (m.deg h.good h.sp.rem)).2
  by_cases n : D.Eligible X x
  · obtain ⟨_,⟨i,k,ei,a⟩,j,l,ej,b⟩ := m.resolve_left (not_not.mpr n)
    have ia := (mem_insert.mp k).resolve_left a.rail.ne.symm
    have rim := (near_iff h.toPrime.rev (e := {x,j})).mpr ⟨j,l,b.rail,n,ej,rfl⟩
    rw [p.due_one h.toPrime.rev rim a.rail (disjoint_left.mp h.sp.2.2.1 ia),b.cost,← a.cost]
    exact p.due_le ((near_iff h.toPrime).mpr ⟨i,ia,a.rail,n,ei,rfl⟩)
  · have e : ¬ (D.near X x B A).Nonempty := by
      rintro ⟨g,k⟩
      obtain ⟨_,_,_,j,_⟩ := (near_iff h.toPrime.rev).mp k
      exact n j
    rw [p.due_empty e]
    exact Nat.zero_le _

theorem Best.cover [Fintype V] (h : p.Best X x A B) (m : u ∈ smark (rest E X) x A)
    (l : v ∈ smark (rest E X) x A) (e : OAdj (rest E X) u v) :
    p.Plain X (insert x A) B u ∨ p.Plain X (insert x A) B v := by
  by_cases a : D.Eligible X u
  · by_cases b : D.Eligible X v
    · have k : p.Hit X u v ((insert x A).erase u) B :=
        ⟨h.move m,mem_erase.mpr ⟨e.1.symm,smark_subset l⟩,
          ⟨a.2.1,b.2.1,e.1,(mem_inside.mp e.2).1⟩,a,b⟩
      have t := k.either
      rwa [insert_erase (smark_subset m)] at t
    exact Or.inr (Or.inl b)
  exact Or.inl (Or.inl a)

theorem Best.pair [Fintype V] (h : p.Best X x A B) :
    ∃ u v, u ∈ smark (rest E X) x A ∧ v ∈ smark (rest E X) x A ∧
      p.Plain X (insert x A) B u ∧ p.Plain X (insert x A) B v ∧ OAdj (rest E X) u v := by
  classical
  by_contra no
  have f := h.good.four
  obtain ⟨c,lt,col⟩ := h.sp.rem_side
  let W := smark (rest E X) x A
  let L := p.Plain X (insert x A) B
  apply h.sp.not_hcol_side f.ncol
  refine ⟨fun i => if i ∈ W then (if L i then 0 else 1) else c i,?_,?_⟩
  · intro i
    dsimp only
    split
    · split <;> decide
    exact lt i
  intro g m
  obtain ⟨l,z⟩ := mem_inside.mp m
  by_cases meet : ∃ i ∈ g, i ∈ W
  · obtain ⟨i,k,a⟩ := meet
    obtain ⟨j,n,rfl⟩ := eq_pair_of_card_two (smark_ordinary f h.opt h.deg l z k a) k
    have b : j ∈ W := smark_closed f h.opt h.deg l z k a (by simp)
    have e : OAdj (rest E X) i j := ⟨n.symm,l⟩
    have one : L i ∨ L j := h.cover a b e
    have both : ¬ (L i ∧ L j) := fun t => no ⟨i,j,a,b,t.1,t.2,e⟩
    refine ⟨i,by simp,j,by simp,?_⟩
    simp only [a,b,ite_true]
    split_ifs <;> first | decide | tauto
  push Not at meet
  have n : x ∉ g := fun a => meet x a (self_mem_smark f h.opt)
  obtain ⟨i,k,j,t,d⟩ := col _ (mem_del.mpr ⟨m,n⟩)
  exact ⟨i,k,j,t,by simpa [meet i k,meet j t] using d⟩

theorem guide [Fintype V] (p : D.Plan) (X : Finset V) : Guide (rest E X) (p.Best X) := by
  intro x A B h
  obtain ⟨i,j,m,n,a,b,e⟩ := h.pair
  have go (u) (t : u ∈ smark (rest E X) x A) (z : p.Plain X (insert x A) B u) :
      Low (rest E X) u ∧ p.Best X u B ((insert x A).erase u) := by
    have s := h.move t
    refine ⟨⟨s.sp.rem,z.deg s.good s.sp.rem⟩,s.flip ?_⟩
    rwa [insert_erase (smark_subset t)]
  exact ⟨i,j,m,n,(go _ m a).1,(go _ n b).1,e.1,e.2,(go _ m a).2,(go _ n b).2⟩

end Base.Plan
end BK9.Branch
