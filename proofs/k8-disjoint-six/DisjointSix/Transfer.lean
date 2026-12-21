import DisjointSix.Weights

/-! ## Branch.Motion -/

section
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

end

/-! ## Branch.Weak -/

section
/-! The local split arguments from lean-a021/Hyper/Low, with independence removed. -/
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

end

/-! ## Branch.Prime -/

section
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

end

/-! ## Branch.Bill -/

section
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

end

/-! ## Branch.Hit -/

section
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

end

/-! ## Branch.Meet -/

section
/-! Two marked cycles with the same edges off the hole. Adapted from lean-a021/Hyper/Returning, allowing different ambient families. -/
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

end

/-! ## Branch.Fan -/

section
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

end

/-! ## Branch.Neutral -/

section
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

end

/-! ## Branch.Guide -/

section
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

end

/-! ## Branch.Return -/

section
/-! The return walk from lean-a021/Hyper/Walk. Only the current split needs to carry the guide predicate. -/
open Finset
namespace BK9.Branch
open Hyper
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)}

variable {L : V → Finset V → Finset V → Prop}

/-- **Returning step.**  If the mark on the side `B` of the current split meets the mark of a
record lying in `B` and closed there, and the current hole is on the far side of that record, the
record's split and the current hole form a `RetInput`. -/
theorem hit_case (hC : Four E) {x : V} {A B : Finset V} (hl : LowSplit E x A B) {r : WRec V}
    (hok : Cur E r.x r.A r.B r.z) (hKB : kset E r ⊆ B)
    (hclB : ∀ e ∈ E, e ⊆ B → (∃ u ∈ e, u ∈ kset E r) → e ⊆ kset E r) (hxrB : x ∈ r.B)
    {w : V} (hwT : w ∈ smark E x B) (hwK : w ∈ kset E r) : RetInput E := by
  have hTr := hC.tight hok.hl
  have hTB := hC.tight hl.symm
  have hwfr := hC.wf_side (insert r.x r.A)
  have hFr := hok.hl.1.1.not_hcol_side hC.ncol
  have hoptr := hC.sideOpt hok.hl.1 hTr
  have hKS : kset E r ⊆ smark E r.x r.A := erase_subset _ _
  have hrxK : r.x ∉ kset E r := fun h => (mem_kset.mp h).1 rfl
  have hrxS : r.x ∈ smark E r.x r.A := self_mem_smark hC hok.hl.1
  -- both neighbours of the record's hole lie in `I = T ∩ K r`
  have hI : ∀ a, ({r.x, a} : Finset V) ∈ inside E (insert r.x r.A) → a ≠ r.x →
      a ∈ smark E x B ∩ kset E r := by
    intro a ha hah
    refine mark_both_nbrs hwfr hFr hoptr hrxS (I := smark E x B ∩ kset E r)
      (fun u hu => hKS (mem_inter.mp hu).2) (fun h => hrxK (mem_inter.mp h).2)
      ⟨w, mem_inter.mpr ⟨hwT, hwK⟩⟩ ?_ ha hah
    rintro e he hrxe ⟨u, hue, hu⟩
    obtain ⟨heE, heA⟩ := mem_inside.mp he
    obtain ⟨huT, huK⟩ := mem_inter.mp hu
    have h1 : e ⊆ smark E r.x r.A := smark_closed hC hok.hl.1 hTr heE heA hue (hKS huK)
    have h2 : e ⊆ kset E r := fun y hy =>
      mem_kset.mpr ⟨fun h : y = r.x => hrxe (h ▸ hy), h1 hy⟩
    have h3 : e ⊆ insert x B := fun y hy => mem_insert_of_mem (hKB (h2 hy))
    have h4 : e ⊆ smark E x B := smark_closed hC hl.1.symm hTB heE h3 hue huT
    exact fun y hy => mem_inter.mpr ⟨h4 hy, h2 hy⟩
  have hedge : ({r.x, r.z} : Finset V) ∈ inside E (insert r.x r.A) :=
    mem_inside.mpr ⟨hok.edge, pair_subset_of_mem (mem_insert_self _ _) (smark_subset hok.zS)⟩
  -- the other neighbour of the record's hole
  have hz' : ∃ z', z' ∈ smark E r.x r.A ∧ z' ≠ r.x ∧ z' ≠ r.z ∧
      ({r.x, z'} : Finset V) ∈ inside E (insert r.x r.A) := by
    obtain ⟨p, q, hpq, hp, hq, hpS, hqS, hpe, hqe, hall⟩ := markOf_pair hwfr hFr hoptr hrxS
    rcases hall _ hedge (mem_insert_self _ _) with h | h
    · have hzp : r.z = p := pair_right_eq h hok.zx
      exact ⟨q, hqS, hq, fun h' => hpq (hzp.symm.trans h'.symm), hqe⟩
    · have hzq : r.z = q := pair_right_eq h hok.zx
      exact ⟨p, hpS, hp, fun h' => hpq (h'.trans hzq), hpe⟩
  -- a vertex of `I` adjacent to the record's hole is adjacent to the current hole
  have hclaim : ∀ u, u ∈ smark E x B ∩ kset E r → ({r.x, u} : Finset V) ∈ E →
      ({x, u} : Finset V) ∈ E := by
    intro u hu hrxu
    obtain ⟨huT, huK⟩ := mem_inter.mp hu
    by_contra hno
    obtain ⟨a, b, hab, hau, hbu, -, -, hae, hbe, -⟩ :=
      markOf_pair (hC.wf_side (insert x B)) (hl.1.symm.1.not_hcol_side hC.ncol)
        (hC.sideOpt hl.1.symm hTB) huT
    have huB : u ∈ B := hKB huK
    have aux : ∀ c, ({u, c} : Finset V) ∈ inside E (insert x B) →
        c ∈ kset E r ∧ ({u, c} : Finset V) ∈ inside E (insert r.x r.A) := by
      intro c hce
      obtain ⟨hceE, hcesub⟩ := mem_inside.mp hce
      have hcx : c ≠ x := by
        intro hcx
        refine hno ?_
        rw [pair_comm, ← hcx]
        exact hceE
      have hcB : c ∈ B := (mem_insert.mp (hcesub (by simp))).resolve_left hcx
      have hK := hclB _ hceE (pair_subset_of_mem huB hcB) ⟨u, by simp, huK⟩
      exact ⟨hK (by simp), mem_inside.mpr ⟨hceE, fun y hy => smark_subset (hKS (hK hy))⟩⟩
    obtain ⟨haK, haF⟩ := aux a hae
    obtain ⟨hbK, hbF⟩ := aux b hbe
    have hrF : ({r.x, u} : Finset V) ∈ inside E (insert r.x r.A) :=
      mem_inside.mpr ⟨hrxu, pair_subset_of_mem (mem_insert_self _ _) (smark_subset (hKS huK))⟩
    have hnot : ∀ c, c ∈ kset E r → ({u, c} : Finset V) ≠ {r.x, u} := by
      intro c hc h
      have hmem : r.x ∈ ({u, c} : Finset V) := h ▸ (by simp)
      rcases mem_insert.mp hmem with h' | h'
      · exact hrxK (h' ▸ huK)
      · exact hrxK (mem_singleton.mp h' ▸ hc)
    rcases three_edges (smark_hdeg hC hok.hl.1 hTr (hKS huK)).le haF hbF hrF
      (by simp) (by simp) (by simp) with h | h | h
    · exact hab (pair_right_eq h hau)
    · exact hnot a haK h
    · exact hnot b hbK h
  obtain ⟨z', hz'S, hz'x, hz'z, hz'e⟩ := hz'
  exact ⟨r.x, r.A, r.B, r.z, z', x, hok.hl, hok.zS, hok.zlow, hok.zx, hok.edge, hz'S, hz'x, hz'z,
    (mem_inside.mp hz'e).1, hl.low, hxrB, hclaim _ (hI r.z hedge hok.zx) hok.edge,
    hclaim _ (hI z' hz'e hz'x) (mem_inside.mp hz'e).1⟩

/-- **Non-returning step.**  If no vertex of the mark on the side `B` other than the hole is
touched, the hole moves to a low vertex of that mark; the invariant survives and the new hole is a
newly touched vertex. -/
theorem fresh_step (hC : Four E) (go : Guide E L) {x : V} {A B : Finset V} {z : V} {Tch : Finset V}
    {hist : List (WRec V)} (hinv : Inv E x A B z Tch hist)
    (ready : L x B A) (hfresh : ∀ w ∈ smark E x B, w ≠ x → w ∉ Tch) :
    ∃ x' z', L x' A ((insert x B).erase x') ∧ x' ∈ verts E ∧ x' ∉ Tch ∧ x' ∈ smark E x B ∧
      Inv E x' ((insert x B).erase x') A z' (Tch ∪ smark E x B) (⟨x, A, B, z⟩ :: hist) := by
  have hl := hinv.cur.hl
  have hT := hC.tight hl
  have hTB := hC.tight hl.symm
  have hxA : x ∉ A := hl.1.1.notMem_left
  have hdis : Disjoint A B := hl.1.1.2.2.1
  have hxS : x ∈ smark E x A := self_mem_smark hC hl.1
  have hxT : x ∈ smark E x B := self_mem_smark hC hl.1.symm
  have hpick : ∃ x' z', x' ∈ smark E x B ∧ z' ∈ smark E x B ∧ Low E x' ∧ Low E z' ∧ z' ≠ x' ∧
      ({x', z'} : Finset V) ∈ E ∧ x' ≠ x ∧ L x' A ((insert x B).erase x') := by
    obtain ⟨u, v, hu, hv, hlu, hlv, huv, he,gu,gv⟩ := go x B A ready
    by_cases hux : u = x
    · exact ⟨v, u, hv, hu, hlv, hlu, huv, by rw [pair_comm]; exact he,
        fun h => huv (hux.trans h.symm),gv⟩
    · exact ⟨u, v, hu, hv, hlu, hlv, huv.symm, he, hux,gu⟩
  obtain ⟨x', z', hx'T, hz'T, hx'low, hz'low, hz'x', he', hx'x,next⟩ := hpick
  have hx'B : x' ∈ B := mem_of_smark_ne hx'T hx'x
  have hx'Tch : x' ∉ Tch := hfresh x' hx'T hx'x
  have hl' : LowSplit E x' ((insert x B).erase x') A :=
    hC.of_smark hl.1.symm hTB hx'T hx'low.2
  have hS' : smark E x' ((insert x B).erase x') = smark E x B := smark_move_eq (smark_subset hx'T)
  have hA'B : ∀ u, u ∈ (insert x B).erase x' → u ≠ x → u ∈ B := fun u hu hux =>
    (mem_insert.mp (mem_erase.mp hu).2).resolve_left hux
  have hBA' : ∀ u, u ∈ B → u ≠ x' → u ∈ (insert x B).erase x' := fun u hu hux =>
    mem_erase.mpr ⟨hux, mem_insert_of_mem hu⟩
  refine ⟨x', z', next, hl'.1.1.1, hx'Tch, hx'T,
    ⟨hl', by rw [hS']; exact hz'T, hz'low, hz'x', he'⟩, ?_, ?_, ?_⟩
  · rw [hS']
    exact subset_union_right
  · intro w hw
    rw [hS']
    rcases mem_union.mp hw with hw | hw
    · rcases hinv.i0 w hw with h | ⟨r, hr, h⟩
      · by_cases hwx : w = x
        · exact Or.inl (hwx ▸ hxT)
        · exact Or.inr ⟨⟨x, A, B, z⟩, List.mem_cons_self, mem_kset.mpr ⟨hwx, h⟩⟩
      · exact Or.inr ⟨r, List.mem_cons_of_mem _ hr, h⟩
    · exact Or.inl hw
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · -- the record just made
      have hKA : kset E (⟨x, A, B, z⟩ : WRec V) ⊆ A := fun u hu =>
        mem_of_smark_ne (mem_kset.mp hu).2 (mem_kset.mp hu).1
      refine ⟨hinv.cur, fun u hu => mem_union_left _ (hinv.sub (mem_kset.mp hu).2),
        Or.inr ⟨hKA, ?_⟩, ?_, fun _ => hx'B, ?_⟩
      · rintro e he heA ⟨u, hue, hu⟩ y hy
        have hsub := smark_closed hC hl.1 hT he (fun y hy => mem_insert_of_mem (heA hy)) hue
          (mem_kset.mp hu).2
        exact mem_kset.mpr ⟨fun h : y = x => hxA (h ▸ heA hy), hsub hy⟩
      · intro u hu hcase
        rcases hcase with ⟨hK, -⟩ | ⟨-, huA'⟩
        · have hzK : z ∈ kset E (⟨x, A, B, z⟩ : WRec V) :=
            mem_kset.mpr ⟨hinv.cur.zx, hinv.cur.zS⟩
          exact absurd (hA'B z (hK hzK) hinv.cur.zx) (disjoint_left.mp hdis (hKA hzK))
        · exact hA'B u huA' (fun h : u = x => hu (mem_union_left _ (hinv.sub (h ▸ hxS))))
      · rw [hS', disjoint_left]
        intro u hu huT
        exact disjoint_left.mp hdis (hKA hu) (mem_of_smark_ne huT (mem_kset.mp hu).1)
    · -- an older record
      have hR := hinv.recs r hr
      have hxK : x ∉ kset E r := fun h => disjoint_left.mp hR.i5 h hxS
      have hKT : ∀ u, u ∈ kset E r → u ∉ smark E x B := fun u hu huT =>
        hfresh u huT (fun h : u = x => hxK (h ▸ hu)) (hR.i1 hu)
      have hx'K : x' ∉ kset E r := fun h => hx'Tch (hR.i1 h)
      refine ⟨hR.ok, fun u hu => mem_union_left _ (hR.i1 hu), ?_, ?_, ?_, ?_⟩
      · rcases hR.i2 with ⟨hA, hclA⟩ | ⟨hB, hclB⟩
        · exact Or.inr ⟨hA, hclA⟩
        · refine Or.inl ⟨fun u hu => hBA' u (hB hu) (fun h : u = x' => hx'K (h ▸ hu)), ?_⟩
          rintro e he heA' ⟨u, hue, hu⟩
          by_cases hxe : x ∈ e
          · have hsub := smark_closed hC hl.1.symm hTB he
              (fun y hy => (mem_erase.mp (heA' hy)).2) hxe hxT
            exact absurd (hsub hue) (hKT u hu)
          · exact hclB e he (fun y hy => hA'B y (heA' hy) (fun h : y = x => hxe (h ▸ hy)))
              ⟨u, hue, hu⟩
      · intro u hu hcase
        have huTch : u ∉ Tch := fun h => hu (mem_union_left _ h)
        rcases hcase with ⟨hK, huA⟩ | ⟨hK, huA'⟩
        · exact hR.i3 u huTch
            (Or.inr ⟨fun y hy => hA'B y (hK hy) (fun h : y = x => hxK (h ▸ hy)), huA⟩)
        · exact hR.i3 u huTch
            (Or.inl ⟨hK, hA'B u huA' (fun h : u = x => huTch (hinv.sub (h ▸ hxS)))⟩)
      · intro hK
        exact hR.i3 x' hx'Tch (Or.inl ⟨hK, hx'B⟩)
      · rw [hS', disjoint_left]
        exact hKT

/-- The invariant of the walk gives a `RetInput`, by induction on the number of untouched
vertices. -/
theorem retInput_of_inv (hC : Four E) (go : Guide E L) (n : ℕ) :
    ∀ (x : V) (A B : Finset V) (z : V) (Tch : Finset V) (hist : List (WRec V)),
      ((verts E) \ Tch).card = n → Inv E x A B z Tch hist → L x B A → RetInput E := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x A B z Tch hist hn hinv ready
    by_cases hhit : ∃ w ∈ smark E x B, w ≠ x ∧ w ∈ Tch
    · obtain ⟨w, hwT, hwx, hwTch⟩ := hhit
      have hl := hinv.cur.hl
      have hwB : w ∈ B := mem_of_smark_ne hwT hwx
      have hdis : Disjoint A B := hl.1.1.2.2.1
      rcases hinv.i0 w hwTch with h | ⟨r, hr, hwK⟩
      · exact absurd hwB (disjoint_left.mp hdis (mem_of_smark_ne h hwx))
      · have hR := hinv.recs r hr
        rcases hR.i2 with ⟨hA, -⟩ | ⟨hB, hclB⟩
        · exact absurd hwB (disjoint_left.mp hdis (hA hwK))
        · exact hit_case hC hl hR.ok hB hclB (hR.i4 hB) hwT hwK
    · push Not at hhit
      obtain ⟨x', z', next, hx'V, hx'T, hx'S, hinv'⟩ := fresh_step hC go hinv ready hhit
      refine ih _ ?_ _ _ _ _ _ _ rfl hinv' next
      rw [← hn]
      refine card_lt_card ((ssubset_iff_of_subset ?_).mpr
        ⟨x', mem_sdiff.mpr ⟨hx'V, hx'T⟩, fun h => (mem_sdiff.mp h).2 (mem_union_right _ hx'S)⟩)
      exact sdiff_subset_sdiff (Subset.refl _) subset_union_left

theorem walk {h : V} {A B : Finset V} (hC : Four E) (go : Guide E L)
    (a : L h A B) (ho : OptSplit E h A B) (hT : hdeg (inside E (insert h A)) h = 2) :
    RetInput E := by
  obtain ⟨u,v,hu,hv,hlu,hlv,huv,he,gu,_⟩ := go h A B a
  have hl : LowSplit E u ((insert h A).erase u) B := hC.of_smark ho hT hu hlu.2
  have hS : smark E u ((insert h A).erase u) = smark E h A := smark_move_eq (smark_subset hu)
  refine retInput_of_inv hC go _ u _ B v (smark E h A) [] rfl
    ⟨⟨hl, by rw [hS]; exact hv, hlv, huv.symm, he⟩, by rw [hS], ?_, ?_⟩ gu
  · intro w hw
    rw [hS]
    exact Or.inl hw
  · intro r hr
    exact absurd hr List.not_mem_nil

end BK9.Branch

end
