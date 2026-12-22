import Branch.Bill

/-! A charged edge incident with the hole. Compare either marking of a transported split, including the case where two new charges appear. -/
open Finset
namespace BK9.Branch
open Hyper
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)} {T P : Finset V} {x y h : V}

variable {X Y Z R A B : Finset V} {a b c u v w t z : V}

namespace Base
variable {D : Base E} {e g : Finset V}

namespace Plan
variable {p : D.Plan}

variable {C F : Finset V}

structure Hit (p : D.Plan) (X : Finset V) (x y : V) (A B : Finset V) : Prop extends p.Best X x A B where
  mem : y ∈ A
  rail : Rail E x y
  left : D.Eligible X x
  right : D.Eligible X y

theorem Hit.bill (h : p.Hit X x y A B) : ({x,y} : Finset V) ∈ D.near X x A B :=
  (near_iff h.toPrime).mpr ⟨_,h.mem,h.rail,h.left,h.right,rfl⟩

theorem Hit.owed (h : p.Hit X x y A B) : p.weight {x,y} ≤ p.due X x A B := p.due_le h.bill

theorem Hit.pos (h : p.Hit X x y A B) : 0 < p.due X x A B := (p.positive x y).trans_le h.owed

theorem Hit.mark (h : p.Hit X x y A B) : y ∈ smark (rest E X) x A :=
  h.toTight.close h.rail.ed h.right.1 h.mem

theorem Hit.rev (h : p.Hit X x y A B) : p.Hit X y x ((insert x A).erase y) B :=
  ⟨h.toBest.move h.mark,mem_erase.mpr ⟨h.rail.ne,mem_insert_self ..⟩,
    h.rail.rev,h.right,h.left⟩

theorem Hit.change (h : p.Hit X x y A B) (v : t ∈ X) (k : D.Good (shift X x t))
    (z : x ∈ D.fixed ∨ Rail E x t) :
    ∃ C F, D.Prime (shift X x t) t C F ∧
      inside (rest E (shift X x t)) C = inside (rest E X) A ∧
      D.billed (shift X x t) C F ⊆ D.billed X A B ∧
      D.billed (shift X x t) F C ⊆ D.billed X A B := by
  obtain ⟨C,F,q,l,r⟩ := h.toPrime.shifted v k
  have sub : D.billed (shift X x t) C F ⊆ D.billed X A B := by
    intro g m
    rw [mem_bill,l,r] at m
    refine mem_bill.mpr ⟨m.1,m.2.1,?_⟩
    intro i n
    have nt : i ≠ t := by
      intro e
      subst i
      rcases m.1 with a|a
      · exact (mem_sdiff.mp ((mem_inside.mp (mem_inside.mp a).1).2 n)).2 v
      exact (mem_sdiff.mp ((mem_inside.mp (mem_inside.mp a).1).2 n)).2 v
    obtain ⟨a,b,c⟩ := m.2.2 i n
    refine ⟨fun j => a (mem_shift.mpr (Or.inr ⟨nt,j⟩)),b,?_⟩
    rcases c with g|⟨u,s,d,w⟩
    · exact Or.inl g
    rcases mem_shift.mp s with eq|e
    · subst u
      have xt := z.resolve_left d
      have ty : t ≠ y := fun e => h.right.1 (e ▸ v)
      have := Rail.eq D.M.chain xt w.rev h.rail nt.symm ty
      subst i
      exact h.right.2.2
    exact Or.inr ⟨u,e.2,d,w⟩
  refine ⟨C,F,q,l,sub,?_⟩
  intro g m
  rw [mem_bill] at m
  exact sub (mem_bill.mpr ⟨m.1.symm,m.2⟩)

theorem Hit.ordinary (h : p.Hit X x y A B) (v : t ∈ X) (r : Rail E x t) :
    ∃ C F, D.Prime (shift X x t) t C F ∧ inside (rest E (shift X x t)) C = inside (rest E X) A ∧
      x ∉ D.fixed ∧ t ∉ D.fixed ∧
      (∀ U W, D.Tight (shift X x t) t U W →
        D.billed (shift X x t) U W ⊆ D.billed X A B →
        ∃ z ∈ U, Rail E t z ∧ p.weight {x,y} ≤ p.weight {t,z} ∧
          (p.weight {t,z} = p.weight {x,y} → p.Hit (shift X x t) t z U W)) ∧
      D.billed (shift X x t) C F ⊆ D.billed X A B ∧
      D.billed (shift X x t) F C ⊆ D.billed X A B := by
  have d : hdeg (rest E X) x = 5 := by
    have u := h.good.deg h.sp.rem
    have l := h.good.four.four_le h.sp.rem
    by_contra no
    have c := (h.toBest.other (by omega)).1
    have a : (D.near X x B A).Nonempty := by
      by_contra e
      rw [p.due_empty e] at c
      exact h.pos.not_ge c
    obtain ⟨g,m⟩ := a
    obtain ⟨i,n,s,_,z,_⟩ := (near_iff h.toPrime.rev).mp m
    have eq := Rail.eq D.M.chain r h.rail s (fun e => h.right.1 (e ▸ v)) (fun e => z.1 (e ▸ v))
    exact disjoint_left.mp h.sp.2.2.1 h.mem (eq ▸ n)
  obtain ⟨_,b⟩ := h.good.bind h.sp.rem d
  obtain ⟨_,l,n,k⟩ := b.at_rail h.good r v
  obtain ⟨C,F,q,e,i,j⟩ := h.change v k (Or.inr r)
  refine ⟨C,F,q,e,l,n,?_,i,j⟩
  intro U W s sub
  obtain ⟨a,c⟩ := h.toBest.cmp s sub
  have ne : (D.near (shift X x t) t U W).Nonempty := by
    by_contra f
    rw [p.due_empty f] at a
    exact h.pos.not_ge a
  obtain ⟨g,m⟩ := ne
  obtain ⟨z,o,rz,g₁,g₂,rfl⟩ := (near_iff s.toPrime).mp m
  have xn : x ∉ U := by
    intro xm
    have u := mem_verts.mp (mem_erase.mp (s.sp.2.1 ▸ mem_union_left W xm)).2
    obtain ⟨_,p',i'⟩ := u
    exact (mem_sdiff.mp ((mem_inside.mp p').2 i')).2 (mem_shift.mpr (Or.inl rfl))
  have eq := p.due_one s.toPrime m r.rev xn
  refine ⟨z,o,rz,h.owed.trans (a.trans eq.le),fun e => ⟨c ?_,o,rz,g₁,g₂⟩⟩
  rw [eq,e]
  exact h.owed

theorem Hit.low (h : p.Hit X x y A B) (f : p.First x y) : hdeg (rest E X) x = 4 := by
  obtain ⟨v,r⟩ := f
  obtain ⟨g,k,m⟩ := r.link.1
  have u := h.good.deg h.sp.rem
  have l := h.good.four.four_le h.sp.rem
  by_contra no
  obtain ⟨e,b⟩ := h.good.bind h.sp.rem (by omega)
  have := b.at_group h.good k m
  subst e
  obtain ⟨s,a,n,d⟩ := spare (show p.First x y from ⟨v,r⟩) k m
  have sx := b.inside a n
  obtain ⟨q,_⟩ := b.next h.good a n
  obtain ⟨C,F,t,_,i,j⟩ := h.change sx q (Or.inl (k.fix m))
  have fail (U W) (o : D.Tight (shift X x s) s U W)
      (sub : D.billed (shift X x s) U W ⊆ D.billed X A B) : False := by
    have le := h.owed.trans (h.toBest.cmp o sub).1
    rw [First.cost (show p.First x y from ⟨v,r⟩)] at le
    have bnd : 3 * p.due (shift X x s) s U W ≤ 2 * 6 ^ p.r x := by
      unfold due
      rw [mul_sum]
      refine (sum_le_card_nsmul _ _ _ ?_).trans (Nat.mul_le_mul_right _ (near_card o))
      intro g mg
      obtain ⟨u,_,_,_,_,rfl⟩ := (near_iff o.toPrime).mp mg
      exact d u
    have : 0 < 6 ^ p.r x := by positivity
    omega
  rcases t.choose with t|t
  · exact fail _ _ t i
  exact fail _ _ t j

end Plan
end Base
end BK9.Branch
