import Seven.Weights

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

/-! Two marked cycles with the same edges off the hole. Adapted from BK9/Return.lean, allowing different ambient families. -/
open Finset
namespace BK9.Branch
open Hyper
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)}

variable {x y w t : V} {A B C F : Finset V} {J : Finset (Finset V)}

theorem neighbors (hC : Four E) (hl : OptSplit E x A B)
    (d : hdeg (inside E (insert x A)) x = 2) {u : V} (hu : u ∈ smark E x A) :
    ∃ a b, a ≠ b ∧ a ≠ u ∧ b ≠ u ∧ a ∈ smark E x A ∧ b ∈ smark E x A ∧
      ({u, a} : Finset V) ∈ E ∧ ({u, b} : Finset V) ∈ E ∧
      ∀ c, ({u, c} : Finset V) ∈ E → c ∈ insert x A → c = a ∨ c = b := by
  obtain ⟨a, b, hab, hau, hbu, ha, hb, hea, heb, hall⟩ :=
    markOf_pair (hC.wf_side _) (hl.1.not_hcol_side hC.ncol) (hC.sideOpt hl d) hu
  refine ⟨a, b, hab, hau, hbu, ha, hb, (mem_inside.mp hea).1, (mem_inside.mp heb).1,
    fun c hc hcA => ?_⟩
  rcases hall _ (mem_inside.mpr ⟨hc, pair_sub (smark_subset hu) hcA⟩) (by simp) with h | h
  · exact Or.inl (pair_right_inj' h.symm hau).symm
  · exact Or.inr (pair_right_inj' h.symm hbu).symm

/-- Given one neighbour `a` of a mark vertex `u` inside its side, the other neighbour. -/
theorem partner (hC : Four E) (hl : OptSplit E x A B)
    (d : hdeg (inside E (insert x A)) x = 2) {u a : V} (hu : u ∈ smark E x A)
    (ha : ({u, a} : Finset V) ∈ E) (haA : a ∈ insert x A) :
    ∃ b, b ≠ a ∧ b ≠ u ∧ b ∈ smark E x A ∧ ({u, b} : Finset V) ∈ E ∧
      ∀ c, ({u, c} : Finset V) ∈ E → c ∈ insert x A → c = a ∨ c = b := by
  obtain ⟨p, q, hpq, hpu, hqu, hp, hq, hep, heq, hall⟩ := neighbors hC hl d hu
  rcases hall a ha haA with h | h
  · refine ⟨q, fun hqa => hpq (h.symm.trans hqa.symm), hqu, hq, heq, fun c hc hcA => ?_⟩
    rw [h]
    exact hall c hc hcA
  · refine ⟨p, fun hpa => hpq (hpa.trans h), hpu, hp, hep, fun c hc hcA => ?_⟩
    rw [h]
    exact (hall c hc hcA).symm

theorem meet (g : Four E) (k : Four J) (p : OptSplit E x A B) (s : OptSplit J t C F)
    (d : hdeg (inside E (insert x A)) x = 2) (r : hdeg (inside J (insert t C)) t = 2)
    (e : inside J C = inside E A)
    (m : y ∈ smark E x A) (n : y ∈ smark J t C) (i : y ≠ x) (j : y ≠ t)
    (wA : w ∈ A) (xw : ({x,w} : Finset V) ∈ E) :
    w ∈ C ∧ ({t,w} : Finset V) ∈ J := by
  have wx : w ≠ x := fun v => p.1.notMem_left (v ▸ wA)
  have wM : w ∈ smark E x A :=
    smark_closed g p d xw (pair_sub (mem_insert_self ..) (mem_insert_of_mem wA))
      (by simp : x ∈ _) (self_mem_smark g p) (by simp)
  have h : w ∈ (smark E x A).erase x ∩ (smark J t C).erase t := by
    refine mark_both_nbrs (F := inside E (insert x A)) (h := x) (g.wf_side _)
      (p.1.not_hcol_side g.ncol) (g.sideOpt p d) (self_mem_smark g p)
      (fun _ z => (mem_erase.mp (mem_inter.mp z).1).2)
      (fun z => (mem_erase.mp (mem_inter.mp z).1).1 rfl)
      ⟨y,mem_inter.mpr ⟨mem_erase.mpr ⟨i,m⟩,mem_erase.mpr ⟨j,n⟩⟩⟩ ?_
      (mem_inside.mpr ⟨xw,pair_sub (mem_insert_self ..) (mem_insert_of_mem wA)⟩) wx
    rintro a ha xa ⟨u,ua,um⟩ v va
    obtain ⟨l,z⟩ := mem_inside.mp ha
    have left : a ⊆ A := fun _ c => (mem_insert.mp (z c)).resolve_left (fun eq => xa (eq ▸ c))
    have l' : a ∈ inside J C := e.symm ▸ (mem_inside.mpr ⟨l,left⟩ : a ∈ inside E A)
    obtain ⟨l',z'⟩ := mem_inside.mp l'
    obtain ⟨a₁,a₂⟩ := mem_inter.mp um
    exact mem_inter.mpr ⟨mem_erase.mpr ⟨fun eq => xa (eq ▸ va),
      smark_closed g p d l z ua (mem_erase.mp a₁).2 va⟩,
      mem_erase.mpr ⟨fun eq => s.1.notMem_left (eq ▸ z' va),
        smark_closed k s r l' (z'.trans (subset_insert ..)) ua (mem_erase.mp a₂).2 va⟩⟩
  obtain ⟨wt,z⟩ := mem_erase.mp (mem_inter.mp h).2
  have wc := (mem_insert.mp (smark_subset z)).resolve_left wt
  refine ⟨wc,?_⟩
  obtain ⟨a,b,ab,_,_,ma,mb,ea,eb,_⟩ := neighbors k s r z
  by_cases at' : a = t
  · rw [pair_comm,← at']
    exact ea
  by_cases bt : b = t
  · rw [pair_comm,← bt]
    exact eb
  have back (u) (mu : u ∈ smark J t C) (ut : u ≠ t) (wu : ({w,u} : Finset V) ∈ J) :
      ({w,u} : Finset V) ∈ inside E A := by
    rw [← e]
    exact mem_inside.mpr ⟨wu,pair_sub wc ((mem_insert.mp (smark_subset mu)).resolve_left ut)⟩
  obtain ⟨u,_,_,_,_,all⟩ := partner g p d wM (a := x) (by rwa [pair_comm]) (mem_insert_self ..)
  have ends (v) (h : ({w,v} : Finset V) ∈ inside E A) : v = u := by
    obtain ⟨q,m⟩ := mem_inside.mp h
    have va := m (by simp : v ∈ _)
    exact (all v q (mem_insert_of_mem va)).resolve_left (fun eq => p.1.notMem_left (eq ▸ va))
  exact False.elim (ab ((ends a (back _ ma at' ea)).trans (ends b (back _ mb bt eb)).symm))

end BK9.Branch

/-! Type I triangles cannot support a charge. The two exchanges would give a common ordinary neighbour of the high triangle. -/
open Finset
namespace BK9.Branch
open Hyper
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)} {T P : Finset V} {x y h : V}

variable {X Y Z R A B : Finset V} {a b c u v w t z : V}

namespace Base
variable {D : Base E} {e g : Finset V}

namespace Plan
variable {p : D.Plan}

theorem Hit.edge (h : p.Hit X x y A B) : ({x,y} : Finset V) ∈ rest E X :=
  mem_inside.mpr ⟨h.rail.ed.2,pair_sub (h.good.mem h.sp.rem)
    (mem_sdiff.mpr ⟨subset_verts h.rail.ed.2 (by simp),h.right.1⟩)⟩

theorem Hit.tip (h : p.Hit X x y A B) :
    ∃ w ∈ A, w ≠ y ∧ ({x,w} : Finset V) ∈ rest E X := by
  obtain ⟨w,wy,wx,m,r,_⟩ := partner h.good.four h.opt h.deg
    (self_mem_smark h.good.four h.opt) h.edge (mem_insert_of_mem h.mem)
  exact ⟨w,(mem_insert.mp (smark_subset m)).resolve_left wx,wy,r⟩

theorem Hit.contact (h : p.Hit X x y A B) (v : t ∈ X) (r : Rail E x t) (s : Rail E y t)
    (wA : w ∈ A) (wy : w ≠ y) (xw : ({x,w} : Finset V) ∈ rest E X) :
    OAdj E t w ∧ ∀ z, ({y,z} : Finset V) ∈ inside (rest E X) A → OAdj E t z → z = y ∨ z = w := by
  obtain ⟨C,F,q,eq,_,_,cont,u,k⟩ := h.ordinary v r
  obtain ⟨z,m,n,e⟩ := h.rev.tip
  have zA := (mem_insert.mp (mem_erase.mp m).2).resolve_left n
  have yz : ({y,z} : Finset V) ∈ inside (rest E (shift X x t)) C := by
    rw [eq]
    exact mem_inside.mpr ⟨e,pair_sub h.mem zA⟩
  have yc := (mem_inside.mp yz).2 (by simp : y ∈ _)
  have forced (U W) (l : D.Tight (shift X x t) t U W)
      (d : D.billed (shift X x t) U W ⊆ D.billed X A B) : y ∈ U := by
    obtain ⟨a,o,i,_,_⟩ := cont U W l d
    have xa : x ≠ a := by
      intro h
      subst a
      obtain ⟨g,mg,xg⟩ := mem_verts.mp (mem_erase.mp (l.sp.2.1 ▸ mem_union_left W o)).2
      exact (mem_sdiff.mp ((mem_inside.mp mg).2 xg)).2 (mem_shift.mpr (Or.inl rfl))
    exact (Rail.eq D.M.chain r.rev s.rev i h.rail.ne xa) ▸ o
  have l := q.choose.resolve_right (fun j => disjoint_left.mp q.sp.2.2.1 yc (forced _ _ j k))
  have yn : y ∉ shift X x t := by simp [mem_shift,h.rail.ne.symm,h.right.1]
  have yt := l.close s.rev.ed yn yc
  obtain ⟨wc,tw⟩ := meet h.good.four l.good.four h.opt l.opt h.deg l.deg eq
    h.mark yt h.rail.ne.symm s.ne wA xw
  have te : OAdj E t w := ⟨ne_of_pair_mem l.good.four.wf tw,(mem_inside.mp tw).1⟩
  refine ⟨te,?_⟩
  intro i yi ti
  have ic : i ∈ C := by
    rw [← eq] at yi
    exact (mem_inside.mp yi).2 (by simp)
  have add (a) (ac : a ∈ C) (ta : OAdj E t a) :
      ({t,a} : Finset V) ∈ inside (rest E (shift X x t)) (insert t C) := by
    obtain ⟨g,mg,ag⟩ := mem_verts.mp (mem_erase.mp (q.sp.2.1 ▸ mem_union_left F ac)).2
    exact mem_inside.mpr ⟨mem_inside.mpr ⟨ta.2,pair_sub (q.good.mem q.sp.rem)
      ((mem_inside.mp mg).2 ag)⟩,pair_sub (mem_insert_self ..) (mem_insert_of_mem ac)⟩
  rcases three_edges l.deg.le (add _ ic ti) (add _ yc s.rev.ed) (add _ wc te)
      (by simp) (by simp) (by simp) with a|a|a
  · exact Or.inl (b2_pair_inj ti.1.symm a)
  · exact Or.inr (b2_pair_inj ti.1.symm a)
  exact False.elim (wy (b2_pair_inj s.ne a).symm)

theorem Hit.triangle (h : p.Hit X x y A B) (v : t ∈ X) (r : Rail E x t) (s : Rail E y t) :
    False := by
  obtain ⟨w,wa,wy,xw⟩ := h.tip
  obtain ⟨z,m,zx,yz⟩ := h.rev.tip
  have za := (mem_insert.mp (mem_erase.mp m).2).resolve_left zx
  have zy := (mem_erase.mp m).1
  obtain ⟨tw,all⟩ := h.contact v r s wa wy xw
  have tz := (h.rev.contact v s r m zx yz).1
  have := (all z (mem_inside.mpr ⟨yz,pair_sub h.mem za⟩) tz).resolve_left zy
  subst z
  exact D.M.chain.fan r.left s.left r.right h.rail.ed r.ed s.ed
    (OAdj.symm ⟨ne_of_pair_mem h.good.four.wf xw,(mem_inside.mp xw).1⟩)
    (OAdj.symm ⟨ne_of_pair_mem h.good.four.wf yz,(mem_inside.mp yz).1⟩) tw.symm

end Plan
end Base
end BK9.Branch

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
