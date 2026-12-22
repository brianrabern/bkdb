import Branch.Prime

/-! Charge the ordinary eligible pairs inside either side, counting the hole with its marked side. -/
open Finset
namespace BK9.Branch
open Hyper
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)} {T P : Finset V} {x y h : V}

variable {X Y Z R A B : Finset V} {a b c u v w t z : V}

namespace Base
variable {D : Base E} {e g : Finset V}

open Classical in
noncomputable def billed (D : Base E) (X xA B : Finset V) :=
  (inside (rest E X) xA ∪ inside (rest E X) B).filter
    fun e => e.card = 2 ∧ ∀ u ∈ e, D.Eligible X u

noncomputable def near (D : Base E) (X : Finset V) (x : V) (A B : Finset V) :=
  (D.billed X (insert x A) B).filter fun e => x ∈ e

theorem mem_bill : e ∈ D.billed X A B ↔
    (e ∈ inside (rest E X) A ∨ e ∈ inside (rest E X) B) ∧
    e.card = 2 ∧ ∀ u ∈ e, D.Eligible X u := by
  simp [billed]

theorem away (q : D.Prime X x A B) :
    del (D.billed X (insert x A) B) x = D.billed X A B := by
  ext e
  rw [mem_del,mem_bill,mem_bill]
  constructor
  · rintro ⟨⟨h,k,l⟩,n⟩
    refine ⟨?_,k,l⟩
    rcases h with a|a
    · obtain ⟨c,d⟩ := mem_inside.mp a
      exact Or.inl (mem_inside.mpr ⟨c,fun _ m => (mem_insert.mp (d m)).resolve_left
        (fun eq => n (eq ▸ m))⟩)
    exact Or.inr a
  rintro ⟨a|a,k,l⟩
  · obtain ⟨c,d⟩ := mem_inside.mp a
    exact ⟨⟨Or.inl (mem_inside.mpr ⟨c,d.trans (subset_insert ..)⟩),k,l⟩,
      fun m => q.sp.notMem_left (d m)⟩
  exact ⟨⟨Or.inr a,k,l⟩,fun m => q.sp.notMem_right ((mem_inside.mp a).2 m)⟩

theorem near_iff (q : D.Prime X x A B) : e ∈ D.near X x A B ↔
    ∃ y ∈ A, Rail E x y ∧ D.Eligible X x ∧ D.Eligible X y ∧ e = {x,y} := by
  constructor
  · intro m
    obtain ⟨m,n⟩ := mem_filter.mp m
    obtain ⟨l,k,h⟩ := mem_bill.mp m
    have i := l.resolve_right (fun a => q.sp.notMem_right ((mem_inside.mp a).2 n))
    obtain ⟨y,ne,rfl⟩ := eq_pair_of_card_two k n
    have hx := h x n
    have hy := h y (by simp)
    obtain ⟨p,s⟩ := mem_inside.mp i
    exact ⟨y,(mem_insert.mp (s (by simp : y ∈ _))).resolve_left ne,
      ⟨hx.2.1,hy.2.1,ne.symm,(mem_inside.mp p).1⟩,hx,hy,rfl⟩
  rintro ⟨y,m,r,l,k,rfl⟩
  have t : ({x,y} : Finset V) ⊆ verts E \ X :=
    pair_sub (mem_sdiff.mpr ⟨subset_verts r.ed.2 (by simp),l.1⟩)
      (mem_sdiff.mpr ⟨subset_verts r.ed.2 (by simp),k.1⟩)
  refine mem_filter.mpr ⟨mem_bill.mpr ⟨Or.inl (mem_inside.mpr
    ⟨mem_inside.mpr ⟨r.ed.2,t⟩,pair_sub (mem_insert_self ..) (mem_insert_of_mem m)⟩),
      card_pair r.ne,?_⟩,by simp⟩
  intro u h
  simp only [mem_insert,mem_singleton] at h
  rcases h with rfl|rfl <;> assumption

theorem near_card (q : D.Tight X x A B) : (D.near X x A B).card ≤ 2 := by
  rw [← q.deg]
  apply card_le_card
  intro e m
  obtain ⟨a,b⟩ := mem_filter.mp m
  exact mem_filter.mpr ⟨(mem_bill.mp a).1.resolve_right
    (fun h => q.sp.notMem_right ((mem_inside.mp h).2 b)),b⟩

namespace Plan
variable {p : D.Plan} {C F : Finset V}

noncomputable def bill (p : D.Plan) (X xA B : Finset V) :=
  ∑ e ∈ D.billed X xA B, p.weight e

noncomputable def due (p : D.Plan) (X : Finset V) (x : V) (A B : Finset V) :=
  ∑ e ∈ D.near X x A B, p.weight e

theorem split_bill (p : D.Plan) (q : D.Prime X x A B) :
    p.bill X (insert x A) B = p.due X x A B + p.bill X A B := by
  unfold bill due near
  rw [← away q,del,sum_filter_add_sum_filter_not]

theorem due_le (p : D.Plan) (m : e ∈ D.near X x A B) : p.weight e ≤ p.due X x A B :=
  single_le_sum (fun _ _ => Nat.zero_le _) m

theorem due_empty (p : D.Plan) (m : ¬ (D.near X x A B).Nonempty) : p.due X x A B = 0 := by
  simp [due,not_nonempty_iff_eq_empty.mp m]

theorem due_one (p : D.Plan) (q : D.Prime X x A B) (m : e ∈ D.near X x A B)
    (r : Rail E x t) (l : t ∉ A) : p.due X x A B = p.weight e := by
  have eq : D.near X x A B = {e} := by
    apply (Finset.Nonempty.subset_singleton_iff (show (D.near X x A B).Nonempty from ⟨e,m⟩)).mp
    intro g n
    obtain ⟨i,a,u,_,_,rfl⟩ := (near_iff q).mp n
    obtain ⟨j,b,v,_,_,rfl⟩ := (near_iff q).mp m
    have k := Rail.eq D.M.chain r u v (fun d => l (d ▸ a)) (fun d => l (d ▸ b))
    simp [k]
  simp [due,eq]

structure Best (p : D.Plan) (X : Finset V) (x : V) (A B : Finset V) : Prop extends D.Tight X x A B where
  min : ∀ Y t C F, D.Tight Y t C F → p.bill X (insert x A) B ≤ p.bill Y (insert t C) F

theorem best (p : D.Plan) : ∃ X x A B, p.Best X x A B := by
  classical
  let P (n : ℕ) := ∃ X x A B, D.Tight X x A B ∧ p.bill X (insert x A) B = n
  have h : ∃ n, P n := by
    obtain ⟨X,x,A,B,q⟩ := D.tight_exists
    exact ⟨_,X,x,A,B,q,rfl⟩
  obtain ⟨X,x,A,B,q,e⟩ := Nat.find_spec h
  exact ⟨X,x,A,B,q,fun Y t C F k => e.le.trans (Nat.find_min' h ⟨Y,t,C,F,k,rfl⟩)⟩

theorem Best.move (q : p.Best X x A B) (m : u ∈ smark (rest E X) x A) :
    p.Best X u ((insert x A).erase u) B := by
  refine ⟨q.toTight.move m,?_⟩
  rw [insert_erase (smark_subset m)]
  exact q.min

theorem Best.cmp (q : p.Best X x A B) (s : D.Tight Y t C F)
    (l : D.billed Y C F ⊆ D.billed X A B) :
    p.due X x A B ≤ p.due Y t C F ∧
    (p.due Y t C F ≤ p.due X x A B → p.Best Y t C F) := by
  have b : p.bill Y C F ≤ p.bill X A B := sum_le_sum_of_subset l
  have a := q.min _ _ _ _ s
  rw [p.split_bill q.toPrime,p.split_bill s.toPrime] at a
  refine ⟨by omega,fun k => ⟨s,?_⟩⟩
  intro Z v U W f
  have u := q.min _ _ _ _ f
  rw [p.split_bill q.toPrime] at u
  rw [p.split_bill s.toPrime]
  omega

theorem Best.other (q : p.Best X x A B) (d : hdeg (rest E X) x = 4) :
    p.due X x A B ≤ p.due X x B A ∧
    (p.due X x B A ≤ p.due X x A B → p.Best X x B A) := by
  apply q.cmp (q.toTight.flip d)
  intro e m
  rw [mem_bill] at m ⊢
  exact ⟨m.1.symm,m.2⟩

end Plan
end Base
end BK9.Branch
