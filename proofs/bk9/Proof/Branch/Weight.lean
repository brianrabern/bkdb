import Branch.Core

/-! A removed link costs 6^i at its first edge and twice that on every other edge. Tied advances suffice on the interior. -/
open Finset
namespace BK9.Branch
open Hyper
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)} {T P : Finset V} {x y h : V}

variable {X Y Z R A B : Finset V} {a b c u v w t z : V}

namespace Base
variable {D : Base E} {e g : Finset V}

namespace Plan
variable {p : D.Plan}

structure Route (p : D.Plan) (a b u v : V) : Prop where
  rail : Rail E a b
  start : D.Ends b a u
  finish : D.Ends a b v
  link : D.Link u v
  lt : p.r u < p.r v

def First (p : D.Plan) (a b : V) := ∃ v, p.Route a b a v

theorem Route.unique (h : p.Route a b u v) (k : p.Route x y w t)
    (eq : ({a,b} : Finset V) = {x,y}) : a = x ∧ b = y ∧ u = w ∧ v = t := by
  have m : a ∈ ({x,y} : Finset V) := eq ▸ mem_insert_self ..
  rcases mem_insert.mp m with rfl|m
  · have := b2_pair_inj h.rail.ne.symm eq
    subst y
    exact ⟨rfl,rfl,h.start.eq h.rail.rev k.start,h.finish.eq h.rail k.finish⟩
  · have := mem_singleton.mp m
    subst y
    rw [pair_comm x] at eq
    have := b2_pair_inj h.rail.ne.symm eq
    subst x
    have i := h.start.eq h.rail.rev k.finish
    have j := h.finish.eq h.rail k.start
    subst t w
    have := h.lt
    have := k.lt
    omega

def Scale (p : D.Plan) (a u : V) := if a ∈ D.fixed then 6 ^ p.r u else 2 * 6 ^ p.r u

def Assign (p : D.Plan) (e : Finset V) (n : ℕ) :=
  ∃ a b u v, p.Route a b u v ∧ e = {a,b} ∧ n = p.Scale a u

open Classical in
noncomputable def weight (p : D.Plan) (e : Finset V) :=
  if h : ∃ n, p.Assign e n then h.choose else 1

theorem Route.value (l : p.Route a b u v) : p.weight {a,b} = p.Scale a u := by
  have h : ∃ n, p.Assign {a,b} n := ⟨_,a,b,u,v,l,rfl,rfl⟩
  rw [weight,dite_eq_left h]
  obtain ⟨i,j,k,z,m,e,r⟩ := h.choose_spec
  obtain ⟨rfl,rfl,rfl,rfl⟩ := l.unique m e
  exact r

theorem choices (p : D.Plan) (a b : V) :
    (∃ u v, p.Route a b u v) ∨ (∃ u v, p.Route b a u v) ∨ p.weight {a,b} = 1 := by
  unfold weight
  split
  · rename_i h
    obtain ⟨_,i,j,u,v,t,e,_⟩ := h
    have m : i ∈ ({a,b} : Finset V) := by rw [e]; simp
    rcases mem_insert.mp m with rfl|m
    · have := b2_pair_inj t.rail.ne.symm e.symm
      subst j
      exact Or.inl ⟨_,_,t⟩
    have := mem_singleton.mp m
    subst b
    rw [pair_comm a] at e
    have := b2_pair_inj t.rail.ne.symm e.symm
    subst j
    exact Or.inr (Or.inl ⟨_,_,t⟩)
  exact Or.inr (Or.inr rfl)

theorem Route.large (l : p.Route a b u v) : 1 < p.weight {a,b} := by
  have h : 1 < 6 ^ p.r u := one_lt_pow₀ (by decide) (p.bounds l.link.1).1.ne'
  rw [l.value,Scale]
  split <;> omega

theorem positive (p : D.Plan) (a b : V) : 0 < p.weight {a,b} := by
  rcases p.choices a b with ⟨_,_,h⟩|⟨_,_,h⟩|e
  · exact lt_trans (by decide) h.large
  · rw [pair_comm]
    exact lt_trans (by decide) h.large
  omega

theorem First.cost (h : p.First a b) : p.weight {a,b} = 6 ^ p.r a := by
  obtain ⟨_,l⟩ := h
  rw [l.value,Scale,ite_eq_left l.link.1.fix]

theorem First.oneWay (h : p.First a b) (k : p.First b a) : False := by
  obtain ⟨_,l⟩ := h
  obtain ⟨_,m⟩ := k
  exact l.rail.ne (l.unique m (pair_comm ..)).1

theorem Ends.forward (m : D.Ends a b v) (i : Rail E a b) (j : Rail E b t)
    (n : b ∉ D.fixed) (d : a ≠ t) : D.Ends b t v := by
  cases m with
  | stop h => exact False.elim (n h)
  | step _ k e l =>
    have := Rail.eq D.M.chain i.rev j k d e
    subst_vars
    exact l

structure Jump (D : Base E) (a b t c : V) : Prop where
  first : Rail E a b
  mid : Rail E b t
  last : Rail E t c
  bfree : b ∉ D.fixed
  tfree : t ∉ D.fixed
  at' : a ≠ t
  bc : b ≠ c

theorem Jump.rev (j : Jump D a b t c) : Jump D c t b a :=
  ⟨j.last.rev,j.mid.rev,j.first.rev,j.tfree,j.bfree,j.bc.symm,j.at'.symm⟩

theorem Route.next (l : p.Route a b u v) (j : Jump D a b t c) : p.Route t c u v :=
  ⟨j.last,.step j.tfree j.mid.rev j.bc.symm (.step j.bfree j.first.rev j.at'.symm l.start),
    Ends.forward (Ends.forward l.finish j.first j.mid j.bfree j.at') j.mid j.last j.tfree j.bc,
    l.link,l.lt⟩

theorem Route.prev (l : p.Route b a u v) (j : Jump D a b t c) : p.Route c t u v :=
  ⟨j.last.rev,
    Ends.forward (Ends.forward l.start j.first j.mid j.bfree j.at') j.mid j.last j.tfree j.bc,
    .step j.tfree j.mid.rev j.bc.symm (.step j.bfree j.first.rev j.at'.symm l.finish),l.link,l.lt⟩

theorem Jump.unit (j : Jump D a b t c) (l : p.weight {a,b} = 1) : p.weight {t,c} = 1 := by
  rcases p.choices t c with ⟨u,v,k⟩|⟨u,v,k⟩|e
  · have := (k.prev j.rev).large
    omega
  · have := (k.next j.rev).large
    rw [pair_comm b] at this
    omega
  exact e

theorem Route.drop (l : p.Route b a u v) (j : Jump D a b t c)
    (k : p.weight {a,b} ≤ p.weight {t,c}) :
    c ∉ D.fixed ∧ p.weight {t,c} = p.weight {a,b} := by
  rw [pair_comm a,pair_comm t,l.value,(l.prev j).value,Scale,Scale,ite_eq_right j.bfree] at *
  have : 0 < 6 ^ p.r u := by positivity
  split at k
  · omega
  rename_i n
  exact ⟨n,by rw [ite_eq_right n]⟩

theorem below {i j : ℕ} (l : i < j) : 3 * (2 * 6 ^ i) ≤ 6 ^ j := by
  have h : 6 ^ (i+1) ≤ 6 ^ j := Nat.pow_le_pow_right (by decide) l
  rw [pow_succ] at h
  omega

theorem incident (p : D.Plan) (hx : D.Pos x) (y : V) :
    p.First x y ∨ 3 * p.weight {x,y} ≤ 6 ^ p.r x := by
  rcases p.choices x y with ⟨u,v,l⟩|⟨u,v,l⟩|e
  · have eq := l.start.point hx.fix
    subst u
    exact Or.inl ⟨_,l⟩
  · have eq := l.finish.point hx.fix
    subst v
    right
    have := below l.lt
    rw [pair_comm,l.value,Scale]
    split <;> omega
  right
  have := below (p.bounds hx).1
  rw [e]
  omega

theorem spare (h : p.First x y) (k : D.Group g) (m : x ∈ g) :
    ∃ s ∈ g, s ≠ x ∧ ∀ t, 3 * p.weight {s,t} ≤ 6 ^ p.r x := by
  obtain ⟨v,l⟩ := h
  have n := group_iff.mpr k
  obtain ⟨s,a,f⟩ := p.order.free _ n _ m (l.lt.trans_le (p.bounds l.link.2.1).2)
  have eq := p.order.same _ n _ a _ m
  refine ⟨s,a,?_,?_⟩
  · intro b
    subst s
    exact (lt_asymm l.lt (f _ l.link l.link.2.1.mem))
  intro t
  rcases p.incident (k.pos a) t with ⟨w,r⟩|b
  · have := f _ r.link r.link.2.1.mem
    have := r.lt
    omega
  rwa [eq] at b

end Plan
end Base
end BK9.Branch
