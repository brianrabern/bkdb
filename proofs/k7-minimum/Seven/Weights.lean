import Seven.Selection

/-! Remove any group with a position free of remaining links. The final rank is reserved for the groups that remain. -/
open Finset
namespace BK9.Branch
open Hyper
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)} {T P : Finset V} {x y h : V}

variable {X Y Z R A B : Finset V} {a b c u v w t z : V}

namespace Base
variable {D : Base E} {e g : Finset V}

variable {G : Finset (Finset V)} {r : V → ℕ} {N : ℕ}

structure Order (D : Base E) (G : Finset (Finset V)) (N : ℕ) (r : V → ℕ) : Prop where
  top : 0 < N
  bounds : ∀ g ∈ G, ∀ u ∈ g, 0 < r u ∧ r u ≤ N
  same : ∀ g ∈ G, ∀ u ∈ g, ∀ v ∈ g, r u = r v
  unique : ∀ g ∈ G, ∀ u ∈ g, ∀ e ∈ G, ∀ v ∈ e, r u < N → r u = r v → g = e
  core : ∀ g ∈ G, ∀ u ∈ g, r u = N → ∃ v, D.Link u v ∧ v ∈ G.biUnion id ∧ r v = N
  free : ∀ g ∈ G, ∀ u ∈ g, r u < N → ∃ s ∈ g, ∀ v, D.Link s v → v ∈ G.biUnion id → r v < r u

theorem order_exists (h : ∀ g ∈ G, D.Group g) : ∃ N r, D.Order G N r := by
  classical
  induction G using Finset.strongInductionOn with
  | _ G ih =>
    by_cases stop : ∀ g ∈ G, ∀ u ∈ g, ∃ v, D.Link u v ∧ v ∈ G.biUnion id
    · refine ⟨1,fun _ => 1,by decide,fun _ _ _ _ => ⟨by decide,le_rfl⟩,
        fun _ _ _ _ _ _ => rfl,?_,?_,?_⟩
      · intro _ _ _ _ _ _ _ _ l
        contradiction
      · intro g m u n _
        obtain ⟨v,p,l⟩ := stop _ m _ n
        exact ⟨v,p,l,rfl⟩
      intro _ _ _ _ l
      contradiction
    push Not at stop
    obtain ⟨g,m,s,a,b⟩ := stop
    obtain ⟨N,r,o⟩ := ih (G.erase g) (erase_ssubset m) (fun i mi => h _ (mem_erase.mp mi).2)
    let t (u : V) := if u ∈ g then 1 else r u + 1
    have dis (e) (k : e ∈ G.erase g) (u) (n : u ∈ e) : u ∉ g :=
      fun l => (mem_erase.mp k).1 ((h _ (mem_erase.mp k).2).eq (h _ m) n l)
    have high (e) (k : e ∈ G.erase g) (u) (n : u ∈ e) : t u = r u + 1 := by
      simp [t,dis _ k _ n]
    have split (e) (me : e ∈ G) : e = g ∨ e ∈ G.erase g :=
      or_iff_not_imp_left.mpr fun l => mem_erase.mpr ⟨l,me⟩
    have hn := o.top
    refine ⟨N+1,t,by omega,?_,?_,?_,?_,?_⟩
    · intro e me u n
      rcases split _ me with rfl|k
      · simp [t,n]
      rw [high _ k _ n]
      have := o.bounds _ k _ n
      omega
    · intro e me u n v l
      rcases split _ me with rfl|k
      · simp [t,n,l]
      rw [high _ k _ n,high _ k _ l,o.same _ k _ n _ l]
    · intro e me u n z mz v l d eq
      rcases split _ me with rfl|k <;> rcases split _ mz with rfl|i
      · rfl
      · rw [high _ i _ l] at eq
        have := o.bounds _ i _ l
        simp [t,n] at eq
        omega
      · rw [high _ k _ n] at eq
        have := o.bounds _ k _ n
        simp [t,l] at eq
        omega
      rw [high _ k _ n,high _ i _ l] at eq
      rw [high _ k _ n] at d
      exact o.unique _ k _ n _ i _ l (by omega) (by omega)
    · intro e me u n d
      rcases split _ me with rfl|k
      · simp [t,n] at d
        omega
      rw [high _ k _ n] at d
      obtain ⟨v,p,l,y⟩ := o.core _ k _ n (by omega)
      obtain ⟨z,mz,vz⟩ := mem_biUnion.mp l
      exact ⟨v,p,mem_biUnion.mpr ⟨z,(mem_erase.mp mz).2,vz⟩,by rw [high _ mz _ vz,y]⟩
    · intro e me u n d
      rcases split _ me with rfl|k
      · exact ⟨s,a,fun v p l => False.elim (b v p l)⟩
      rw [high _ k _ n] at d
      obtain ⟨w,j,c⟩ := o.free _ k _ n (by omega)
      refine ⟨w,j,?_⟩
      intro v p l
      obtain ⟨z,mz,vz⟩ := mem_biUnion.mp l
      change v ∈ z at vz
      rw [high _ k _ n]
      rcases split _ mz with rfl|i
      · have := o.bounds _ k _ n
        simp [t,vz]
        omega
      rw [high _ i _ vz]
      have := c v p (mem_biUnion.mpr ⟨z,i,vz⟩)
      omega

open Classical in
noncomputable def groups (D : Base E) := D.active.filter D.Group

theorem group_iff : g ∈ D.groups ↔ D.Group g := by
  simp only [groups,mem_filter]
  exact ⟨And.right,fun h => ⟨h.mem,h⟩⟩

structure Plan (D : Base E) where
  N : ℕ
  r : V → ℕ
  order : D.Order D.groups N r

theorem plan (D : Base E) : Nonempty D.Plan := by
  obtain ⟨n,r,p⟩ := order_exists (D := D) (G := D.groups) (fun _ m => group_iff.mp m)
  exact ⟨n,r,p⟩

theorem Pos.mem (m : D.Pos u) : u ∈ D.groups.biUnion id := by
  obtain ⟨g,k,l⟩ := m
  exact mem_biUnion.mpr ⟨g,group_iff.mpr k,l⟩

namespace Plan
variable (p : D.Plan)

theorem bounds (l : D.Pos u) : 0 < p.r u ∧ p.r u ≤ p.N := by
  obtain ⟨g,h,i⟩ := l
  exact p.order.bounds _ (group_iff.mpr h) _ i

theorem different (l : D.Link u v) (d : p.r u < p.N) : p.r u ≠ p.r v := by
  obtain ⟨g,k,i⟩ := l.1
  obtain ⟨e,h,j⟩ := l.2.1
  intro eq
  have := p.order.unique _ (group_iff.mpr k) _ i _ (group_iff.mpr h) _ j d eq
  subst e
  exact l.separate k i j

end Plan
end Base
end BK9.Branch

/-! Capacity in the remaining groups. Two links per selected position leave none available for a second selected endpoint. -/
open Finset
namespace BK9.Branch
open Hyper
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)} {T P : Finset V} {x y h : V}

variable {X Y Z R A B : Finset V} {a b c u v w t z : V}

namespace Base
variable {D : Base E} {e g : Finset V}

theorem Plan.tight (p : D.Plan) (q : D.Good X) (l : D.Link x y) (a : x ∉ X)
    (b : y ∉ X) (i : p.r x = p.N) (_j : p.r y = p.N) : False := by
  classical
  let G := D.groups.filter fun g => ∃ u ∈ g, p.r u = p.N
  let S := G.biUnion id
  have group (g) (m : g ∈ G) := group_iff.mp (mem_filter.mp m).1
  have dis : (G : Set (Finset V)).PairwiseDisjoint id := by
    intro g m e n ne
    exact disjoint_left.mpr fun _ h k => ne ((group _ m).eq (group _ n) h k)
  have count : 3 * G.card ≤ S.card := by
    unfold S
    rw [card_biUnion dis]
    have s := sum_le_sum (s := G) (f := fun _ => 3) (g := fun g => g.card)
      (fun g m => (group g m).sz)
    simpa [mul_comm] using s
  have few : (S \ X).card ≤ G.card := by
    have sub : S \ X ⊆ G.biUnion (fun g => g \ X) := by
      intro u h
      obtain ⟨m,n⟩ := mem_sdiff.mp h
      obtain ⟨g,k,t⟩ := mem_biUnion.mp m
      exact mem_biUnion.mpr ⟨g,k,mem_sdiff.mpr ⟨t,n⟩⟩
    refine ((card_le_card sub).trans card_biUnion_le).trans ?_
    have z : ∀ g ∈ G, (g \ X).card ≤ 1 := by
      intro g m
      exact card_le_one.mpr fun _ u _ v => q.solo (group _ m).mem (mem_sdiff.mp u).1
        (mem_sdiff.mp v).1 (mem_sdiff.mp u).2 (mem_sdiff.mp v).2
    simpa using (sum_le_sum z)
  have here (u) (m : D.Pos u) (h : p.r u = p.N) : u ∈ S := by
    obtain ⟨g,k,l⟩ := m
    exact mem_biUnion.mpr ⟨g,mem_filter.mpr ⟨group_iff.mpr k,u,l,h⟩,l⟩
  let L (u) := (S ∩ X).filter (D.Link u)
  have covers : S ∩ X ⊆ (S \ X).biUnion L := by
    intro u m
    obtain ⟨v,w⟩ := mem_inter.mp m
    obtain ⟨g,k,n⟩ := mem_biUnion.mp v
    obtain ⟨h,z,t,top⟩ := mem_filter.mp k
    obtain ⟨c,uc,_,mc⟩ := p.order.core _ h u n ((p.order.same _ h _ n _ t).trans top)
    exact mem_biUnion.mpr ⟨c,mem_sdiff.mpr ⟨here c uc.2.1 mc,uc.2.2.1 X q w⟩,
      mem_filter.mpr ⟨m,uc.rev⟩⟩
  have le (u) (_ : u ∈ S \ X) : (L u).card ≤ 2 := by
    by_contra! d
    obtain ⟨v,w,t,m,n,o,vw,vt,wt⟩ := two_lt_card_iff.mp d
    exact wt ((mem_filter.mp m).2.two (mem_filter.mp n).2 (mem_filter.mp o).2 vw vt)
  have strict : (L x).card < 2 := by
    by_contra! d
    obtain ⟨v,m,w,n,ne⟩ := one_lt_card.mp d
    have out (z) (h : z ∈ L x) : y ≠ z :=
      fun e => b (e ▸ (mem_inter.mp (mem_filter.mp h).1).2)
    exact ne (l.two (mem_filter.mp m).2 (mem_filter.mp n).2 (out _ m) (out _ n))
  have d := sum_lt_sum le ⟨x,mem_sdiff.mpr ⟨here x l.1 i,a⟩,strict⟩
  have c := lt_of_le_of_lt ((card_le_card covers).trans card_biUnion_le) d
  simp only [sum_const,smul_eq_mul] at c
  have := card_sdiff_add_card_inter S X
  omega

end Base
end BK9.Branch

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

/-! The local split arguments from BK9/Hypergraph.lean, with independence removed. -/
open Finset
namespace BK9.Branch
open Hyper
variable {V : Type} [DecidableEq V]

structure Four (E : Finset (Finset V)) : Prop where
  wf : WF E
  ncol : ¬ HCol E 4
  deg5 : ∀ v, Rem E 4 v → hdeg E v ≤ 5

variable {E : Finset (Finset V)} {x : V} {A B : Finset V}

theorem Four.four_le (hC : Four E) {v : V} (hv : Rem E 4 v) : 4 ≤ hdeg E v :=
  le_hdeg_of_rem hC.wf hC.ncol hv

theorem Four.wf_side (hC : Four E) (X : Finset V) : WF (inside E X) :=
  hC.wf.mono (inside_subset E X)

section Tight

variable (hC : Four E) (ho : OptSplit E x A B) (hT : hdeg (inside E (insert x A)) x = 2)

include hC ho hT in
theorem Four.sideOpt :
    ∀ u, Rem (inside E (insert x A)) 2 u → hdeg (inside E (insert x A)) u ≤ 2 :=
  fun _ hu => hT ▸ ho.side_le hC.ncol hC.wf hu

include hC ho in
theorem self_mem_smark : x ∈ smark E x A :=
  (mem_markOf (hC.wf_side _) (ho.1.not_hcol_side hC.ncol)).mpr ho.1.rem_side

include hC ho hT in
theorem smark_hdeg {u : V} (hu : u ∈ smark E x A) : hdeg (inside E (insert x A)) u = 2 :=
  markOf_hdeg (hC.wf_side _) (ho.1.not_hcol_side hC.ncol) (hC.sideOpt ho hT) hu

include hC ho hT in
theorem smark_closed {e : Finset V} (he : e ∈ E) (heA : e ⊆ insert x A) {u : V} (hue : u ∈ e)
    (hu : u ∈ smark E x A) : e ⊆ smark E x A :=
  markOf_closed (hC.wf_side _) (ho.1.not_hcol_side hC.ncol) (hC.sideOpt ho hT)
    (mem_inside.mpr ⟨he, heA⟩) hue hu

include hC ho hT in
theorem smark_ordinary {e : Finset V} (he : e ∈ E) (heA : e ⊆ insert x A) {u : V} (hue : u ∈ e)
    (hu : u ∈ smark E x A) : e.card = 2 :=
  markOf_ordinary (hC.wf_side _) (ho.1.not_hcol_side hC.ncol) (hC.sideOpt ho hT)
    (mem_inside.mpr ⟨he, heA⟩) hue hu

include hC ho hT in
/-- A vertex of the mark is the hole of an optimal split with the same other side. -/
theorem Four.move_smark {u : V} (hu : u ∈ smark E x A) :
    OptSplit E u ((insert x A).erase u) B :=
  ho.move hC.ncol hC.wf ((mem_markOf (hC.wf_side _) (ho.1.not_hcol_side hC.ncol)).mp hu)
    (by rw [smark_hdeg hC ho hT hu, hT])

include hC ho hT in
theorem rem_of_mem_smark {u : V} (hu : u ∈ smark E x A) : Rem E 4 u :=
  (hC.move_smark ho hT hu).1.rem

include hC ho hT in
theorem hdeg_of_mem_smark {u : V} (hu : u ∈ smark E x A) : hdeg E u = 4 ∨ hdeg E u = 5 := by
  have h1 := hC.four_le (rem_of_mem_smark hC ho hT hu)
  have h2 := hC.deg5 u (rem_of_mem_smark hC ho hT hu)
  omega

include hC ho hT in
theorem tight_move {u : V} (hu : u ∈ smark E x A) :
    hdeg (inside E (insert u ((insert x A).erase u))) u = 2 := by
  rw [insert_erase (smark_subset hu)]
  exact smark_hdeg hC ho hT hu

end Tight

section LowSplit

variable (hC : Four E) (hl : LowSplit E x A B)

include hC hl in
theorem Four.tight : hdeg (inside E (insert x A)) x = 2 := by
  have h1 := hl.1.1.two_le_side hC.wf hC.ncol
  have h2 := hl.1.1.symm.two_le_side hC.wf hC.ncol
  have h3 := hl.1.1.side_add_le hC.wf
  have h4 := hl.2
  omega
include hC hl in
/-- Every edge at a low hole lies inside one of the two sides. -/
theorem Four.edge {e : Finset V} (he : e ∈ E) (hx : x ∈ e) :
    e ⊆ insert x A ∨ e ⊆ insert x B := by
  by_contra hno
  push Not at hno
  have hTA := hC.tight hl
  have hTB := hC.tight hl.symm
  have hdis : Disjoint ((inside E (insert x A)).filter fun e => x ∈ e)
      ((inside E (insert x B)).filter fun e => x ∈ e) := by
    rw [disjoint_left]
    intro g h1 h2
    exact hl.1.1.side_disjoint hC.wf (mem_inside.mp (mem_filter.mp h1).1).1
      (mem_inside.mp (mem_filter.mp h1).1).2 (mem_inside.mp (mem_filter.mp h2).1).2
  have hsub : insert e (((inside E (insert x A)).filter fun e => x ∈ e) ∪
      ((inside E (insert x B)).filter fun e => x ∈ e)) ⊆ E.filter fun e => x ∈ e := by
    intro g hg
    rcases mem_insert.mp hg with rfl | hg
    · exact mem_filter.mpr ⟨he, hx⟩
    · rcases mem_union.mp hg with h | h
      · exact mem_filter.mpr ⟨(mem_inside.mp (mem_filter.mp h).1).1, (mem_filter.mp h).2⟩
      · exact mem_filter.mpr ⟨(mem_inside.mp (mem_filter.mp h).1).1, (mem_filter.mp h).2⟩
  have hnot : e ∉ ((inside E (insert x A)).filter fun e => x ∈ e) ∪
      ((inside E (insert x B)).filter fun e => x ∈ e) := by
    intro h
    rcases mem_union.mp h with h | h
    · exact hno.1 (mem_inside.mp (mem_filter.mp h).1).2
    · exact hno.2 (mem_inside.mp (mem_filter.mp h).1).2
  have hcard := card_le_card hsub
  rw [card_insert_of_notMem hnot, card_union_of_disjoint hdis] at hcard
  unfold hdeg at hTA hTB
  have := hl.2
  unfold hdeg at this
  omega

include hC hl in
theorem Four.edge_card {e : Finset V} (he : e ∈ E) (hx : x ∈ e) : e.card = 2 := by
  rcases hC.edge hl he hx with h | h
  · exact smark_ordinary hC hl.1 (hC.tight hl) he h hx (self_mem_smark hC hl.1)
  · exact smark_ordinary hC hl.1.symm (hC.tight hl.symm) he h hx (self_mem_smark hC hl.1.symm)

include hC hl in
/-- A neighbour of a low hole lies on the mark of its side. -/
theorem Four.nbr {a : V} (ha : ({x, a} : Finset V) ∈ E) (hax : a ≠ x) :
    (a ∈ A ∧ a ∈ smark E x A) ∨ (a ∈ B ∧ a ∈ smark E x B) := by
  have hxe : x ∈ ({x, a} : Finset V) := by simp
  have hae : a ∈ ({x, a} : Finset V) := by simp
  rcases hC.edge hl ha hxe with h | h
  · exact Or.inl ⟨(mem_insert.mp (h hae)).resolve_left hax,
      smark_closed hC hl.1 (hC.tight hl) ha h hxe (self_mem_smark hC hl.1) hae⟩
  · exact Or.inr ⟨(mem_insert.mp (h hae)).resolve_left hax,
      smark_closed hC hl.1.symm (hC.tight hl.symm) ha h hxe (self_mem_smark hC hl.1.symm) hae⟩

end LowSplit

/-- A low vertex of a mark is the hole of a low split with the same other side. -/
theorem Four.of_smark (hC : Four E) (ho : OptSplit E x A B)
    (hT : hdeg (inside E (insert x A)) x = 2) {u : V} (hu : u ∈ smark E x A)
    (hlow : hdeg E u = 4) : LowSplit E u ((insert x A).erase u) B :=
  ⟨hC.move_smark ho hT hu, hlow⟩

end BK9.Branch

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
