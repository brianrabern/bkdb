import Branch.Weight

/-! Propagation of a marked cost. The flow inequalities at the two ends imply the link condition without choosing coordinates on each path. -/
open Finset
namespace BK9.Branch
open Hyper
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)} {T P : Finset V} {x y h : V}

variable {X Y Z R A B : Finset V} {a b c u v w t z : V}

namespace Base
variable {D : Base E} {e g : Finset V}

namespace Plan
variable {p : D.Plan}

structure Motion (p : D.Plan) (M : Finset V → V → V → Prop) : Prop where
  rev : ∀ {X a b}, M X a b → M X b a
  info : ∀ {X a b}, M X a b → D.Good X ∧ D.Eligible X a ∧ D.Eligible X b ∧ Rail E a b
  advance : ∀ {X a b}, M X a b → ¬ D.Pos b → ∃ t c, Jump D a b t c ∧ t ∈ X ∧ ¬ Rail E a t ∧
    p.weight {a,b} ≤ p.weight {t,c} ∧
    (p.weight {t,c} = p.weight {a,b} → M (shift X b t) t c)

def BoundEnd (D : Base E) (X : Finset V) (a b : V) : Prop :=
  ∃ u, D.Pos u ∧ D.Ends a b u ∧ u ∉ X ∧
    ∀ Y, D.Good Y → ∀ f, Flow E D.fixed X Y f → bit Y u ≤ bit Y b - f b a

theorem Jump.pull (j : Jump D a b t c) (m : t ∈ X) (n : b ∉ X)
    (h : BoundEnd D (shift X b t) t c) : BoundEnd D X a b := by
  obtain ⟨u,pos,e,uout,d⟩ := h
  have ut : u ≠ t := fun eq => j.tfree (eq ▸ pos.fix)
  refine ⟨u,pos,.step j.bfree j.mid j.at' (.step j.tfree j.last j.bc e),
    fun l => uout (mem_shift.mpr (Or.inr ⟨ut,l⟩)),?_⟩
  intro Y q f g
  let k := pulse b t
  have s : Flow E D.fixed X (shift X b t) k := shifted D.M.chain j.mid j.bfree j.tfree n m
  have r : Flow E D.fixed (shift X b t) Y (fun i v => f i v - k i v) := by
    constructor
    · intro i v
      have := g.anti i v
      have := s.anti i v
      omega
    · intro i l v
      rw [g.stop _ l,s.stop _ l]
      omega
    intro i v z l r a b
    have := g.net l r a b
    have := s.net l r a b
    omega
  have x := d Y q _ r
  have kc : k c t = 0 := by simp [k,pulse,j.bc.symm,j.mid.ne.symm]
  have y := g.net j.bfree j.first.rev j.mid j.at'
  have z := g.net j.tfree j.mid.rev j.last j.bc
  rw [bit_out n] at y
  rw [bit_in m] at z
  have := g.anti b t
  have := g.anti t c
  have := q.sum j.last
  omega

namespace Motion
variable [Fintype V] {M : Finset V → V → V → Prop} (s : Motion p M)
include s

theorem bound (m : M X a b) (l : p.weight {a,b} = 1) : BoundEnd D X a b := by
  let bad (i j : V) := ∃ Y, M Y i j ∧ p.weight {i,j} = 1 ∧ ¬ BoundEnd D Y i j
  by_contra n
  refine stop_advance D.M.chain bad ?_ ⟨X,m,l,n⟩
  intro i j h
  obtain ⟨Y,v,w,no⟩ := h
  obtain ⟨_,_,hj,r⟩ := s.info v
  have ng : ¬ D.Pos j := by
    intro g
    exact no ⟨j,g,.stop g.fix,hj.1,fun _ _ _ f => by rw [f.stop _ g.fix,sub_zero]⟩
  obtain ⟨t,c,jp,mt,ni,_,cont⟩ := s.advance v ng
  have wt := jp.unit w
  exact ⟨r,t,c,jp.mid,jp.last,jp.at',jp.bc,ni,_,cont (wt.trans w.symm),wt,
    fun d => no (jp.pull mt hj.1 d)⟩

theorem unit (m : M X a b) (l : p.weight {a,b} = 1) : False := by
  obtain ⟨u,pu,eu,nu,du⟩ := s.bound m l
  obtain ⟨v,pv,ev,nv,dv⟩ := s.bound (s.rev m) (by rwa [pair_comm])
  obtain ⟨q,_,_,r⟩ := s.info m
  have link : D.Link u v := by
    refine ⟨pu,pv,?_,a,b,r,eu,ev⟩
    intro Y k i j
    obtain ⟨f,g⟩ := q.link.symm.trans k.link
    have y := du _ k _ g
    have z := dv _ k _ g
    rw [bit_in i] at y
    rw [bit_in j] at z
    have := g.anti a b
    have := k.sum r
    omega
  rcases lt_trichotomy (p.r u) (p.r v) with h|h|h
  · have k : p.Route b a u v := ⟨r.rev,eu,ev,link,h⟩
    have := k.large
    rw [pair_comm] at this
    omega
  · have d := (p.bounds pu).2
    have e : p.r u = p.N := d.eq_or_lt.resolve_right fun t => p.different link t h
    exact p.tight q link nu nv e (h.symm.trans e)
  have k : p.Route a b v u := ⟨r,ev,eu,link.rev,h⟩
  have := k.large
  omega

theorem head (m : M X a b) (k : p.Route b a u v) : p.First b a := by
  let bad (i j : V) := ∃ Y, M Y i j ∧ p.Route j i u v ∧ j ∉ D.fixed
  by_cases n : b ∈ D.fixed
  · have := k.start.point n
    subst u
    exact ⟨_,k⟩
  exfalso
  refine stop_advance D.M.chain bad ?_ ⟨X,m,k,n⟩
  intro i j h
  obtain ⟨Y,l,r,jn⟩ := h
  obtain ⟨t,c,jp,_,ni,le,cont⟩ := s.advance l (fun g => jn g.fix)
  obtain ⟨cn,eq⟩ := r.drop jp le
  exact ⟨jp.first,t,c,jp.mid,jp.last,jp.at',jp.bc,ni,_,cont eq,r.prev jp,cn⟩

theorem first (m : M X a b) : p.First a b ∨ p.First b a := by
  rcases p.choices a b with ⟨_,_,h⟩|⟨_,_,h⟩|e
  · exact Or.inl (s.head (s.rev m) h)
  · exact Or.inr (s.head m h)
  exact False.elim (s.unit m e)

end Motion
end Plan
end Base
end BK9.Branch
