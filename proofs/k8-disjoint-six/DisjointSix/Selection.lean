import DisjointSix.Priorities

/-! ## Reverse.Position -/

section
/-! At maximum displacement a removable representative started on D.
Its five group-mates consume five of its nine possible incident edges. -/
open Finset
namespace BK9.Reverse
open K6Free
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D Q R T E L : Finset V} {x y z p : V} {X : Finset (Finset V)}
  {a b c d : Board V} {i j : ℕ}

omit [DecidableRel G.Adj] in
theorem Fixed.off (v : Fixed G Q X) (n : Nodes G D X) (h : p ∈ Q) (m : p ∈ Dᶜ) :
    Q.erase p ⊆ D ∧ Q.erase p ∈ X := by
  obtain ⟨_,x,_,k⟩ := v
  have s := (n _ k).1
  have eq : p = x := by
    by_contra ne
    exact mem_compl.mp m (s (mem_erase.mpr ⟨ne,h⟩))
  exact eq ▸ And.intro s k

theorem Walk.start_ready (w : Walk G a i b) : Ready G a := by
  induction w with
  | start r => exact r
  | next _ _ ih => exact ih

theorem Displaced.original (t : Displaced G a b) (g : Minimum G) (f : G.CliqueFree 7)
    (r : y ∈ removable G b.H 3) (m : Member G b.X y) : Original G a y := by
  have up := t.reach.agree.groups
  have mm := up.member.mpr m
  refine ⟨?_,mm⟩
  by_contra n
  obtain ⟨Q,E,k,s,hy,count,moves⟩ := t.reach.ready.marked g f r m
  have ra := t.reach.choose_spec.start_ready
  have v := ((up Q).mpr k).off ra.focus.stable.marks.nodes (s hy) (mem_compl.mpr n)
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (E.erase y).card by
    rw [card_erase_of_mem hy]; omega)
  obtain ⟨ne,ze⟩ := mem_erase.mp hz
  obtain ⟨c,step⟩ := moves _ ze
  have zo : Original G a z :=
    ⟨v.1 (mem_erase.mpr ⟨ne,s ze⟩),⟨Q,(up Q).mpr k,s ze⟩⟩
  exact (step.up (fun e => n e.1) zo).not_ge (t.orig _ (t.reach.step step))

theorem Member.five (m : Member G b.X p) (t : Ready G b) (hp : p ∈ b.H)
    (s : Align G b c) (k : Ready G c) (u : p ∈ c.H) :
    ∃ P ⊆ b.D, P ⊆ c.D ∧ P.card = 5 ∧ ∀ v ∈ P, G.Adj p v := by
  obtain ⟨Q,q,h⟩ := m
  refine ⟨Q.erase p,(q.off t.focus.stable.marks.nodes h hp).1,
    (((s.groups _).mp q).off k.focus.stable.marks.nodes h u).1,
    (unique_minus q.1 h).card_eq,fun v hv => ?_⟩
  exact q.1.isClique h (mem_erase.mp hv).2 (mem_erase.mp hv).1.symm

theorem Member.outside (m : Member G b.X p) (t : Ready G b) (r : p ∈ removable G b.H 3)
    (g : Minimum G) (l : T ⊆ b.D) (no : ∀ x ∈ T, ¬ Member G b.X x) :
    degIn G T p ≤ 1 := by
  obtain ⟨Q,q,h⟩ := m
  have dj : Disjoint (Q.erase p) T := disjoint_left.mpr fun z hz e =>
    no z e ⟨Q,q,(mem_erase.mp hz).2⟩
  have sub := (q.off t.focus.stable.marks.nodes h (mem_removable.mp r).1).1
  have hi := degIn_mono (G := G) (union_subset sub l) p
  have cap := (degIn_le_degree (G := G) (b.D ∪ b.H) p).trans (g.degree_le _)
  rw [degIn_union dj,degIn_erase_self] at hi
  have eq := clique_deg q.1 h
  have d : Disjoint b.D b.H := disjoint_compl_right
  rw [degIn_union d] at cap
  have lo := t.focus.stable.split.1.degree g r
  unfold Board.H at cap
  omega

end BK9.Reverse

end

/-! ## Reverse.Eliminate -/

section
/-! If no charged ordinary vertex can be removed, no group
representative can be removed either. -/
open Finset
namespace BK9.Reverse
open K6Free
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D Q P R T E L : Finset V} {x y z p : V}
  {a b c d : Board V} {i j : ℕ}

theorem degree_two (s : Ready G b) (g : Minimum G) (r : p ∈ removable G b.H 3) :
    2 ≤ degIn G (removable G b.H 3) p := by
  have h := s.focus.stable.split.1
  have bad := h.not_three g
  have cap := (h.degree g r)
  by_cases e : degIn G b.H p = 4
  · exact rem_neighbors bad r e
  change 3 ≤ degIn G b.H p ∧ degIn G b.H p ≤ 4 at cap
  have u : anchors G b.H p ⊆ anchors G (removable G b.H 3) p := by
    intro v hv
    obtain ⟨m,d⟩ := mem_anchors.mp hv
    exact mem_anchors.mpr ⟨low_propagates bad r (by omega) m d,d⟩
  exact (show 2 ≤ degIn G b.H p from by omega).trans (card_le_card u)

theorem Displaced.no_group (t : Displaced G a b) (g : Minimum G) (f : G.CliqueFree 7)
    (n : ∀ x ∈ removable G b.H 3, ¬ Charged G a x)
    (m : p ∈ removable G b.H 3) : ¬ Member G b.X p := by
  classical
  intro mem
  let A := removable G b.H 3
  let Test := fun i : ℕ => ∃ v ∈ A, Member G b.X v ∧ ∃ c, Walk G a i c ∧ v ∈ c.H
  obtain ⟨k,w⟩ := t.reach
  have ex : ∃ i, Test i := ⟨k,p,m,mem,b,w,(mem_removable.mp m).1⟩
  obtain ⟨v,hv,mv,c,u,vc⟩ := Nat.find_spec ex
  obtain ⟨L,sub,cr⟩ := exists_crit c.H (u.ready.focus.stable.split.1.not_three g)
  have e : Entry G a v (Nat.find ex) c L :=
    ⟨u,vc,fun j d l o => Nat.find_min' ex ⟨v,hv,mv,d,l,o⟩,sub,cr⟩
  have vo := t.original g f hv mv
  have sep : Disjoint (anchors G A v) L := by
    apply disjoint_left.mpr
    intro x hx xl
    obtain ⟨xr,vx⟩ := mem_anchors.mp hx
    by_cases mx : Member G a.X x
    · obtain ⟨j,d,s,l,o⟩ := e.earlier vo.1 (sub xl) vx.ne.symm
      exact s.not_ge (Nat.find_min' ex ⟨x,xr,w.agree.groups.member.mp mx,d,l,o⟩)
    have xo : x ∈ a.H := mem_compl.mpr (fun dx =>
      e.no_original g f vo dx mx vx.symm (sub xl))
    exact n _ xr ⟨xo,mx,v,vo.2,vx.symm,_,c,L,e,xl⟩
  have align : Align G b c :=
    ⟨fun Q => (w.agree.groups Q).symm.trans (u.agree.groups Q),
      fun S => (w.agree.labels S).symm.trans (u.agree.labels S)⟩
  obtain ⟨P,pb,pc,sz,adj⟩ := mv.five w.ready (mem_removable.mp hv).1 align u.ready vc
  have dj : Disjoint (anchors G A v ∪ L) P := by
    apply disjoint_left.mpr
    intro x hx xp
    rcases mem_union.mp hx with h|h
    · exact mem_compl.mp (mem_removable.mp (mem_anchors.mp h).1).1 (pb xp)
    exact mem_compl.mp (sub h) (pc xp)
  have lo := e.min_deg vo.1
  have hi := (degIn_le_degree (G := G) (anchors G A v ∪ L ∪ P) v).trans (g.degree_le v)
  rw [degIn_union dj,degIn_union sep] at hi
  have first : 2 ≤ degIn G (anchors G A v) v :=
    (degree_two w.ready g hv).trans (card_le_card (fun _ h =>
      mem_anchors.mpr ⟨h,(mem_anchors.mp h).2⟩))
  have last : P.card ≤ degIn G P v := card_le_card fun x hx => mem_anchors.mpr ⟨hx,adj x hx⟩
  omega

theorem Displaced.clean (t : Displaced G a b) (g : Minimum G) (f : G.CliqueFree 7)
    (n : ∀ x ∈ removable G b.H 3, ¬ Charged G a x) :
    ∃ Q, Clean G b.X b.H Q := by
  have s := t.reach.ready.focus.stable
  have r := t.reach.ready.focus.rem
  have d : ∀ v ∈ removable G b.H 3, degIn G b.H v = 3 :=
    fun v h => (s.low g f h (t.no_group g f n h)).1
  obtain ⟨Q,u,_,c,h⟩ := tight_clique (k := 3) le_rfl (mem_removable.mp r).1
    (s.split.1.not_three g) (mem_removable.mp r).2 (d _ r)
    (fun _ hv hc => (d _ (mem_removable.mpr ⟨hv,hc⟩)).le)
  have q : Block G b.H Q := ⟨u,c,h⟩
  exact ⟨Q,q,fun _ hx => t.no_group g f n (q.rem s.split.1 g hx)⟩

end BK9.Reverse

end

/-! ## Reverse.First -/

section
/-! Up to the first removable member of a reference set, none of its
ordinary neighbours can move. -/
open Finset
namespace BK9.Reverse
open K6Free
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D Q P R T E L : Finset V} {x y z p : V}
  {a b c d : Board V} {i j : ℕ}

def Quiet (G : SimpleGraph V) (a b : Board V) (T : Finset V) :=
  T ⊆ b.H ∧ ∀ x ∈ T, ∀ v, ¬ Member G a.X v → G.Adj x v → (v ∈ a.H ↔ v ∈ b.H)

structure First (G : SimpleGraph V) [DecidableRel G.Adj] (a : Board V)
    (T : Finset V) (i : ℕ) (b : Board V) : Prop where
  walk : Walk G a i b
  prior : ∀ j c, Walk G a j c → ∀ x ∈ T, x ∈ removable G c.H 3 → i ≤ j
  old : T ⊆ a.H
  hits : ∃ x ∈ T, x ∈ removable G b.H 3

theorem Walk.old (w : Walk G a i b) (init : x ∈ a.H) (n : x ∉ b.H) :
    ∃ j c, Walk G a j c ∧ x ∈ removable G c.H 3 := by
  induction w with
  | start => contradiction
  | @next _ b c y z w s ih =>
    by_cases e : x = y
    · exact ⟨_,_,w,e ▸ s.fromH⟩
    exact ih (fun h => n (s.old h e))

theorem first_exists (w : Walk G a i b) (s : T ⊆ a.H) (xT : x ∈ T) (n : x ∉ b.H) :
    ∃ k d, First G a T k d := by
  classical
  let P := fun k => ∃ d, Walk G a k d ∧ ∃ v ∈ T, v ∈ removable G d.H 3
  obtain ⟨j,c,u,r⟩ := w.old (s xT) n
  have ex : ∃ k, P k := ⟨j,c,u,x,xT,r⟩
  obtain ⟨d,t,h⟩ := Nat.find_spec ex
  exact ⟨_,d,t,fun j c l v p m => Nat.find_min' ex ⟨c,l,v,p,m⟩,s,h⟩

theorem Stable.follows {v : V} (s : Stable G b.D b.X) (g : Minimum G) (f : G.CliqueFree 7)
    (r : v ∈ removable G b.H 3) (m : ¬ Member G b.X v)
    (h : x ∈ b.H) (e : G.Adj x v) : x ∈ removable G b.H 3 :=
  low_propagates (s.split.1.not_three g) r (s.low g f r m).1.le h e.symm

theorem First.quiet (k : First G a T i b) (g : Minimum G) (f : G.CliqueFree 7)
    (u : Walk G a j c) (l : j < i) : Quiet G a c T := by
  induction u with
  | start => exact ⟨k.old,fun _ _ _ _ _ => Iff.rfl⟩
  | @next n c d y z u s ih =>
    obtain ⟨sub,stay⟩ := ih (by omega)
    have t : T ⊆ d.H := by
      intro v hv
      apply s.old (sub hv)
      rintro rfl
      have := k.prior _ _ u v hv s.fromH
      omega
    refine ⟨t,fun x hx v m e => (stay x hx v m e).trans ⟨fun h => s.old h ?_,fun h => s.new h ?_⟩⟩
    · rintro rfl
      have no := mt (u.agree.groups.member (x := v)).mpr m
      have r := Stable.follows (b := c) u.ready.focus.stable g f s.fromH no (sub hx) e
      have := k.prior _ _ u x hx r
      omega
    · rintro rfl
      have w := u.next s
      have no := mt (w.agree.groups.member (x := v)).mpr m
      have r := Stable.follows (b := d) w.ready.focus.stable g f s.toH no (t hx) e
      exact l.not_ge (k.prior _ _ w x hx r)

theorem First.intact (k : First G a T i b) (g : Minimum G) (f : G.CliqueFree 7) :
    T ⊆ b.H ∧ ∀ x ∈ T, ∀ v ∈ a.H, ¬ Member G a.X v → G.Adj x v → v ∈ b.H := by
  have u := k.walk
  cases u with
  | start => exact ⟨k.old,fun _ _ _ h _ _ => h⟩
  | @next n c d y z u s =>
    obtain ⟨sub,stay⟩ := k.quiet g f u (by omega)
    constructor
    · intro v hv
      apply s.old (sub hv)
      rintro rfl
      have := k.prior _ _ u v hv s.fromH
      omega
    intro x hx v h m e
    apply s.old ((stay x hx v m e).mp h)
    rintro rfl
    have no := mt (u.agree.groups.member (x := v)).mpr m
    have r := Stable.follows (b := c) u.ready.focus.stable g f s.fromH no (sub hx) e
    have := k.prior _ _ u x hx r
    omega

end BK9.Reverse

end

/-! ## Reverse.Ring -/

section
/-! A putative subset of charged effective vertices of minimum degree two.
The argument does not require a choice of component or parity of a cycle. -/
open Finset
namespace BK9.Reverse
open K6Free
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D Q P R T E L : Finset V} {x y z p q : V}
  {a b c d : Board V} {i j : ℕ}

structure Ring (G : SimpleGraph V) [DecidableRel G.Adj] (a b : Board V)
    (E T : Finset V) : Prop where
  goal : Displaced G a b
  play : Play G b E
  sub : T ⊆ E
  charged : ∀ x ∈ T, Charged G a x
  degree : ∀ x ∈ T, 2 ≤ degIn G T x

namespace Ring

theorem first (t : Ring G a b E T) (n : T.Nonempty) : ∃ i c, First G a T i c := by
  obtain ⟨x,hx⟩ := n
  have e := t.degree x hx
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (anchors G T x).card from by
    unfold degIn at e; omega)
  obtain ⟨zt,xz⟩ := mem_anchors.mp hz
  have u : T ⊆ b.J := t.sub.trans t.play.opt.menu.sub
  have v : T ⊆ a.H := fun _ h => (t.charged _ h).1
  by_cases h : x ∈ b.H
  · have eq := (mem_insert.mp (u hx)).resolve_right (mem_compl.mp h)
    have zd := (mem_insert.mp (u zt)).resolve_left (by grind)
    exact first_exists t.goal.reach.choose_spec v zt (fun g => mem_compl.mp g zd)
  exact first_exists t.goal.reach.choose_spec v hx h

theorem contact (t : Ring G a b E T) (g : Minimum G) (f : G.CliqueFree 7)
    (xt : x ∈ T) (m : Member G a.X p) (e : G.Adj x p) :
    Original G a p ∧ degIn G T p ≤ 2 := by
  obtain ⟨y,s⟩ := t.play.enter g f (t.sub xt)
  have w := t.goal.keep s t.play.free
  have r := t.play.contact g f (t.sub xt) (t.goal.reach.agree.groups.member.mp m) e
  have pm := w.reach.agree.groups.member.mp m
  have d : T.erase x ⊆ b.J.erase x := erase_subset_erase _ (t.sub.trans t.play.opt.menu.sub)
  have o := pm.outside w.reach.ready r g d (fun z hz l =>
    (t.charged _ (mem_erase.mp hz).2).2.1 (w.reach.agree.groups.member.mpr l))
  have up : degIn G T p ≤ degIn G (T.erase x) p + 1 := by
    have k := degIn_insert_of_notMem (G := G) (x := p) (notMem_erase x T)
    rw [insert_erase xt,ite_eq_left e.symm] at k
    omega
  exact ⟨w.original g f r pm,by omega⟩

theorem at_first (t : Ring G a b E T) (g : Minimum G) (f : G.CliqueFree 7)
    (k : First G a T i c) (xt : x ∈ T) (r : x ∈ removable G c.H 3) :
    degIn G c.H x = 3 ∧
    (∀ p, Member G a.X p → G.Adj x p → p ∈ c.H) ∧
    (∀ z ∈ T, G.Adj x z → z ∈ removable G c.H 3) := by
  have u := k.walk.ready.focus.stable
  have no := mt k.walk.agree.groups.member.mpr (t.charged x xt).2.1
  have l := u.low g f r no
  exact ⟨l.1,fun _ m e => (mem_removable.mp
    (u.contacts g f r no (k.walk.agree.groups.member.mp m) e)).1,
    fun _ h e => low_propagates (u.split.1.not_three g) r l.1.le ((k.intact g f).1 h) e⟩

theorem only (t : Ring G a b E T) (g : Minimum G) (f : G.CliqueFree 7)
    (k : First G a T i c) (xt : x ∈ T) (r : x ∈ removable G c.H 3)
    (m : Member G a.X p) (e : G.Adj x p) (n : Member G a.X q) (h : G.Adj x q) : p = q := by
  by_contra ne
  obtain ⟨eq,u,_⟩ := t.at_first g f k xt r
  have d : Disjoint T {p,q} := by
    apply disjoint_left.mpr
    intro v hv k
    have no := (t.charged v hv).2.1
    simp only [mem_insert,mem_singleton] at k
    rcases k with rfl|rfl <;> contradiction
  have sub := union_subset (k.intact g f).1
    (insert_subset (u _ m e) (singleton_subset_iff.mpr (u _ n h)))
  have hi := degIn_mono (G := G) sub x
  rw [degIn_union d,eq] at hi
  have v : ({p,q} : Finset V).card ≤ degIn G {p,q} x := by
    apply card_le_card
    exact fun v hv => mem_anchors.mpr ⟨hv,by
      simp only [mem_insert,mem_singleton] at hv
      rcases hv with rfl|rfl <;> assumption⟩
  rw [card_pair ne] at v
  have := t.degree x xt
  omega

theorem paid (t : Ring G a b E T) (g : Minimum G) (f : G.CliqueFree 7)
    (k : First G a T i c) (xt : x ∈ T) (r : x ∈ removable G c.H 3)
    (m : Member G a.X p) (h : G.Adj x p) :
    ∃ j d L, Entry G a p j d L ∧ x ∈ L ∧ j ≤ i := by
  obtain ⟨_,_,q,n,b,j,d,L,v,l⟩ := t.charged x xt
  have := t.only g f k xt r m h n b
  subst q
  exact ⟨j,d,L,v,l,v.first _ _ k.walk ((t.at_first g f k xt r).2.1 _ m h)⟩

end Ring
end BK9.Reverse

end

/-! ## Reverse.Forest -/

section
/-! A charged effective set has degeneracy at most one. -/
open Finset
namespace BK9.Reverse
open K6Free
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D Q P R T E L : Finset V} {x y z p q : V}
  {a b c d : Board V} {i j : ℕ}

namespace Ring

theorem enclosed (t : Ring G a b E T) (g : Minimum G) (f : G.CliqueFree 7)
    (k : First G a T i c) (xt : x ∈ T) (r : x ∈ removable G c.H 3)
    (e : Entry G a p j d L) (l : j < i) (xl : x ∈ L) :
    anchors G c.H x ⊆ L := by
  obtain ⟨eq,all,_⟩ := t.at_first g f k xt r
  have s : anchors G L x ⊆ anchors G c.H x := by
    intro u hu
    obtain ⟨ul,h⟩ := mem_anchors.mp hu
    refine mem_anchors.mpr ⟨?_,h⟩
    by_cases m : Member G a.X u
    · exact all u m h
    have old := ((k.quiet g f e.walk l).2 x xt u m h).mpr (e.sub ul)
    exact (k.intact g f).2 x xt u old m h
  have size : degIn G c.H x ≤ degIn G L x := eq.le.trans (e.crit.le_degIn xl)
  have u := eq_of_subset_of_card_le s size
  exact u ▸ (show anchors G L x ⊆ L from filter_subset ..)

theorem sole (t : Ring G a b E T) (g : Minimum G) (f : G.CliqueFree 7)
    (k : First G a T i c) (xt : x ∈ T) (r : x ∈ removable G c.H 3)
    (m : Member G a.X p) (adj : G.Adj x p)
    (e : Entry G a p j d L) (xl : x ∈ L) (le : j ≤ i)
    (least : ∀ u ∈ T, u ∈ removable G c.H 3 → ∀ q, Member G a.X q → G.Adj u q →
      ∀ n v, Walk G a n v → q ∈ v.H → j ≤ n)
    (y : V) (hy : y ∈ T) (xy : G.Adj x y) : G.Adj y p := by
  obtain ⟨_,here,prop⟩ := t.at_first g f k xt r
  have ry := prop _ hy xy
  obtain ⟨_,_,q,mq,edge,_⟩ := t.charged y hy
  have qc := (t.at_first g f k hy ry).2.1 _ mq edge
  have po := (t.contact g f xt m adj).1
  by_cases ne : q = p
  · exact ne ▸ edge
  exfalso
  rcases le.lt_or_eq with l|eq
  · have yl := t.enclosed g f k xt r e l xl (mem_anchors.mpr ⟨(k.intact g f).1 hy,xy⟩)
    have ql := t.enclosed g f k hy ry e l yl (mem_anchors.mpr ⟨qc,edge⟩)
    obtain ⟨n,v,h,w,u⟩ := e.earlier po.1 (e.sub ql) ne
    exact h.not_ge (least y hy ry _ mq edge _ _ w u)
  · obtain ⟨C,s,h⟩ := exists_crit c.H (k.walk.ready.focus.stable.split.1.not_three g)
    have z : Entry G a p i c C :=
      ⟨k.walk,here p m adj,fun _ _ w b => eq ▸ e.first _ _ w b,s,h⟩
    obtain ⟨n,v,h,w,u⟩ := z.earlier po.1 qc ne
    have := least y hy ry _ mq edge _ _ w u
    omega

theorem impossible (t : Ring G a b E T) (g : Minimum G) (f : G.CliqueFree 7)
    (n : T.Nonempty) : False := by
  classical
  obtain ⟨i,c,k⟩ := t.first n
  let P := fun j => ∃ x ∈ T, x ∈ removable G c.H 3 ∧ ∃ p, Member G a.X p ∧ G.Adj x p ∧
    ∃ d, Walk G a j d ∧ p ∈ d.H
  have ex : ∃ j, P j := by
    obtain ⟨x,xt,r⟩ := k.hits
    obtain ⟨_,_,p,m,h,_⟩ := t.charged x xt
    exact ⟨i,x,xt,r,p,m,h,c,k.walk,(t.at_first g f k xt r).2.1 _ m h⟩
  obtain ⟨x,xt,r,p,m,h,w,u,o⟩ := Nat.find_spec ex
  obtain ⟨j,d,L,e,l,le⟩ := t.paid g f k xt r m h
  have minimal : ∀ x ∈ T, x ∈ removable G c.H 3 → ∀ p, Member G a.X p → G.Adj x p →
      ∀ n v, Walk G a n v → p ∈ v.H → j ≤ n := by
    intro x a r p m h n v s y
    exact (e.first _ _ u o).trans (Nat.find_min' ex ⟨x,a,r,p,m,h,v,s,y⟩)
  have seen := t.sole g f k xt r m h e l le minimal
  have sub : insert x (anchors G T x) ⊆ anchors G T p := by
    intro v hv
    rcases mem_insert.mp hv with rfl|z
    · exact mem_anchors.mpr ⟨xt,h.symm⟩
    obtain ⟨vT,xv⟩ := mem_anchors.mp z
    exact mem_anchors.mpr ⟨vT,(seen _ vT xv).symm⟩
  have up := (card_le_card sub).trans (t.contact g f xt m h).2
  have nd : x ∉ anchors G T x := fun h => (mem_anchors.mp h).2.ne rfl
  rw [card_insert_of_notMem nd] at up
  have lo := t.degree x xt
  unfold degIn at lo
  omega

end Ring

def Paths (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) : Prop :=
  (∀ x ∈ T, degIn G T x ≤ 2) ∧
  ∀ S ⊆ T, S.Nonempty → ∃ x ∈ S, degIn G S x ≤ 1

theorem Play.acyclic (w : Play G b E) (t : Displaced G a b) (g : Minimum G)
    (f : G.CliqueFree 7) (s : T ⊆ E) (h : ∀ x ∈ T, Charged G a x) :
    ∀ S ⊆ T, S.Nonempty → ∃ x ∈ S, degIn G S x ≤ 1 := by
  intro S u n
  by_contra! no
  exact Ring.impossible ⟨t,w,u.trans s,fun _ hx => h _ (u hx),fun x hx => no x hx⟩ g f n

end BK9.Reverse

end

/-! ## Reverse.Paths -/

section
/-! The rest of the first-departure test. -/
open Finset
namespace BK9.Reverse
open K6Free
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D Q P R T E L : Finset V} {x y z p q : V}
  {a b c d : Board V} {i j : ℕ}

theorem Play.paths (w : Play G b E) (t : Displaced G a b) (g : Minimum G)
    (f : G.CliqueFree 7) (s : T ⊆ E) (h : ∀ x ∈ T, Charged G a x) : Paths G T := by
  refine ⟨fun x hx => ?_,w.acyclic t g f s h⟩
  by_contra! hi
  let S := insert x (anchors G T x)
  have sub : S ⊆ T := insert_subset hx (filter_subset ..)
  have old : S ⊆ a.H := fun _ hv => (h _ (sub hv)).1
  have xt : x ∈ S := mem_insert_self ..
  obtain ⟨v,vs,off⟩ : ∃ v ∈ S, v ∉ b.H := by
    by_contra! n
    have small : S ⊆ {b.y} := fun u hu => mem_singleton.mpr
      ((mem_insert.mp (w.opt.menu.sub (s (sub hu)))).resolve_right (mem_compl.mp (n u hu)))
    have l := card_le_card ((subset_insert x (anchors G T x)).trans small)
    rw [card_singleton] at l
    unfold degIn at hi
    omega
  obtain ⟨i,c,k⟩ := first_exists t.reach.choose_spec old vs off
  have all := (k.intact g f).1
  obtain ⟨u,us,ur⟩ := k.hits
  have r : x ∈ removable G c.H 3 := by
    rcases mem_insert.mp us with rfl|uv
    · exact ur
    have l := mt k.walk.agree.groups.member.mpr (h u (sub us)).2.1
    exact Stable.follows (b := c) k.walk.ready.focus.stable g f ur l (all xt) (mem_anchors.mp uv).2
  obtain ⟨_,no,p,m,e,_⟩ := h x hx
  have xm := mt k.walk.agree.groups.member.mpr no
  have st := k.walk.ready.focus.stable
  have pm := (mem_removable.mp (st.contacts g f r xm (k.walk.agree.groups.member.mp m) e)).1
  have u : insert p (anchors G T x) ⊆ anchors G c.H x := by
    intro z hz
    rcases mem_insert.mp hz with rfl|zT
    · exact mem_anchors.mpr ⟨pm,e⟩
    exact mem_anchors.mpr ⟨all (mem_insert_of_mem zT),(mem_anchors.mp zT).2⟩
  have noP : p ∉ anchors G T x := fun h' => (h _ (mem_anchors.mp h').1).2.1 m
  have bnd : (insert p (anchors G T x)).card ≤ 3 :=
    (card_le_card u).trans (st.low g f r xm).1.le
  rw [card_insert_of_notMem noP] at bnd
  unfold degIn at hi
  omega

omit [Fintype V] in
theorem Paths.no_clique (a : Paths G T) (s : Q ⊆ T) (l : 3 ≤ Q.card)
    (c : CliqueOn G Q) : False := by
  obtain ⟨x,hx,u⟩ := a.2 Q s (card_pos.mp (by omega))
  have t := c.degIn_add_one hx
  omega

theorem Top.no_fresh (t : Top G a b) (w : Play G b E) (g : Minimum G)
    (f : G.CliqueFree 7) (n : ¬ Fresh G a b.y) (h : z ∈ E) : ¬ Fresh G a z := by
  obtain ⟨_,s⟩ := w.enter g f h
  exact fun p => (s.up n p).not_ge (t.fresh _ (t.toDisplaced.keep s w.free))

theorem Top.all_charged (t : Top G a b) (w : Play G b E) (g : Minimum G)
    (f : G.CliqueFree 7) (n : Charged G a b.y) (h : z ∈ E) : Charged G a z := by
  obtain ⟨_,s⟩ := w.enter g f h
  have m : ¬ Fresh G a b.y := fun q => mem_compl.mp n.1 q.1
  have e := s.tie (iff_of_false m (t.no_fresh w g f m h))
  by_contra h'
  exact (s.down n h').not_ge (t.charge _ (t.toDisplaced.keep s w.free) e.le)

end BK9.Reverse

end

/-! ## Reverse.Shape -/

section
/-! The purely graph-theoretic specialisation of nested-013 needed below.
The high graph is a union of paths and triangles. Every triangle lacks
a common neighbour, even among vertices that are not removable. -/
open Finset
namespace BK9.Reverse
open K6Free
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D Q P R T E L J : Finset V} {x y z p q : V}
  {a b c d : Board V}

structure Shape (G : SimpleGraph V) [DecidableRel G.Adj] (L E : Finset V) : Prop where
  degree : ∀ x ∈ E, degIn G E x ≤ 2
  cycles : ∀ S ⊆ E, S.Nonempty → (∀ x ∈ S, 2 ≤ degIn G S x) →
    ∃ Q ⊆ S, G.IsNClique 3 Q
  apart : ∀ Q ⊆ E, G.IsNClique 3 Q → ∀ x ∈ L, ¬ ∀ v ∈ Q, G.Adj x v

/-- Isolated as a proposition, not postulated as an axiom. -/
def Nested : Prop := ∀ (V : Type) [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (J L : Finset V),
    Kernel G J L → Shape G L (highs G L) → False

omit [DecidableEq V] [Fintype V] in
theorem Shape.restrict (a : Shape G J E) (l : L ⊆ J) : Shape G L E :=
  ⟨a.degree,a.cycles,fun Q s c x hx => a.apart Q s c x (l hx)⟩

omit [Fintype V] in
theorem Paths.shape (p : Paths G E) (J : Finset V) : Shape G J E := by
  refine ⟨p.1,?_,?_⟩
  · intro S s n l
    obtain ⟨x,hx,d⟩ := p.2 S s n
    have := l x hx
    omega
  intro Q s c
  exact False.elim (p.no_clique s c.card_eq.ge (fun _ ha _ hb => c.isClique ha hb))

theorem Menu.impossible (m : Menu G J y E) (n : Nested) (u : Shape G J E) : False := by
  rcases m with ⟨L,k,rfl⟩|⟨K,s,c,t,_,l⟩
  · exact n V G J L k (u.restrict k.sub)
  obtain ⟨Q,q,e⟩ := exists_subset_card_eq l
  have sub := q.trans t
  obtain ⟨x,xk,h⟩ := exists_mem_notMem_of_card_lt_card (s := Q) (t := K)
    (by rw [e,c.card_eq]; decide)
  exact u.apart Q q ⟨fun _ a _ b => c.isClique (sub a) (sub b),e⟩ x (s xk)
    (fun v hv => c.isClique xk (sub hv) (by grind))

theorem Top.no_charged (t : Top G a b) (g : Minimum G) (f : G.CliqueFree 7)
    (n : Nested) (r : x ∈ removable G b.H 3) : ¬ Charged G a x := by
  intro h
  obtain ⟨_,o,p,m,e,_⟩ := id h
  have al := t.reach.agree.groups
  have touch : Touch G b.X x := al.touch.mp ⟨p,m,e⟩
  have step := t.reach.ready.repoint g f r (.inr touch)
  have k : Top G a ⟨b.D,b.X,x⟩ :=
    ⟨⟨t.reach.step step,t.orig⟩,t.fresh,t.charge⟩
  obtain ⟨E,w⟩ := step.target.play g f (fun u => o (al.member.mpr u))
  have paths := w.paths k.toDisplaced g f Subset.rfl (fun _ hz => k.all_charged w g f h hz)
  exact w.opt.menu.impossible n (paths.shape _)

theorem Top.clean (t : Top G a b) (g : Minimum G) (f : G.CliqueFree 7) (n : Nested) :
    ∃ Q, Clean G b.X b.H Q :=
  t.toDisplaced.clean g f (fun _ r => t.no_charged g f n r)

def Origin (G : SimpleGraph V) [DecidableRel G.Adj] (a : Board V) (x : V) :=
  ∃ T ∈ tags G a.X a.U, x ∈ T ∧ ∃ S, Label G T S

structure Last (G : SimpleGraph V) [DecidableRel G.Adj] (a b : Board V) : Prop
    extends Top G a b where
  few : ∀ c, Top G a c → count (Origin G a) b.U ≤ count (Origin G a) c.U

theorem Ready.last (r : Ready G a) : ∃ b, Last G a b := by
  classical
  obtain ⟨v,h⟩ := r.top
  let S := univ.filter (Top G a)
  have p : v ∈ S := mem_filter.mpr ⟨mem_univ _,h⟩
  obtain ⟨b,u,m⟩ := exists_min_image S (fun b => count (Origin G a) b.U) ⟨v,p⟩
  exact ⟨b,(mem_filter.mp u).2,fun c t => m c (mem_filter.mpr ⟨mem_univ _,t⟩)⟩

end BK9.Reverse

end

/-! ## Reverse.Origins -/

section
/-! Last priority. Every effective vertex that is not charged is an
original member of a labelled, isolated triangle. -/
open Finset
namespace BK9.Reverse
open K6Free
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D Q P R T E L J : Finset V} {x y z p q : V}
  {a b c d : Board V}

theorem Top.clear (t : Top G a b) (g : Minimum G) (f : G.CliqueFree 7) (n : Nested) :
    ¬ Touch G a.X b.y ∧ ¬ Member G b.X b.y := by
  obtain ⟨Q,u⟩ := t.clean g f n
  have h := u.toBlock.contains t.reach.ready.focus.rem
  exact ⟨mt t.reach.agree.groups.touch.mp (u.clear t.reach.ready.focus.stable g f h),u.free _ h⟩

theorem Last.decrease (l : Last G a b) (t : Top G a c)
    (hz : z ∈ c.H) (h : b.U = c.H.erase z)
    (p : Origin G a c.y) : Origin G a z := by
  have cy := (mem_removable.mp t.reach.ready.focus.rem).1
  have k := l.few c t
  rw [h] at k
  change _ ≤ count (Origin G a) (c.H.erase c.y) at k
  have d := count_swap (Origin G a) hz
  have e := count_swap (Origin G a) (show c.y ∈ c.H from cy)
  by_contra o
  simp [p,o] at d e
  omega

theorem Last.origin (l : Last G a b) (g : Minimum G) (f : G.CliqueFree 7) (n : Nested)
    (w : Play G b E) (h : z ∈ E) (u : ¬ Charged G a z) : Origin G a z := by
  obtain ⟨x,s⟩ := w.enter g f h
  have y := (l.toTop.clear g f n).1
  have fy : ¬ Fresh G a b.y := fun v => y v.2.2
  have t := l.toTop.keep s w.free fy u
  obtain ⟨Q,q⟩ := t.clean g f n
  have p := t.reach.ready.focus.use Q q
  obtain ⟨st,r,o,eq⟩ := w.arrival h
  have zq := q.toBlock.contains r
  have ac := q.toBlock.active st g f q.free
  have tag := q.tag st g f zq
  have lab := (w.release g f h q p).1
  have pres : Present G b (roof G Q) :=
    ⟨Q.erase z,mem_tags.mpr (by rw [eq]; exact tag),lab⟩
  obtain ⟨T,ts,tl⟩ := (l.reach.agree.labels _).mpr pres
  by_contra no
  have outside : z ∉ T := fun v => no ⟨T,ts,v,_,tl⟩
  obtain ⟨v,vt,vp⟩ := tl.return_original ac q.toBlock zq outside st.split g f r w.opt.menu h
  have step := (w.release g f h q vp).2
  have k := l.toTop.keep step w.free fy u
  have old : Origin G a v := ⟨T,ts,vt,_,tl⟩
  exact no (l.decrease k (mem_removable.mp r).1 eq old)

theorem Tag.reference (t : Tag G a.X a.U T) (tx : x ∈ T)
    (hz : Origin G a z ∨ Charged G a z) (e : G.Adj x z)
    (g : Minimum G) (f : G.CliqueFree 7) (h : Ready G a) : z ∈ T := by
  rcases hz with ⟨S,s,ys,_⟩|⟨v,o,p,m,adj,_⟩
  · exact t.closed _ tx _ ((mem_tags.mp s).sub ys) e
  have yn : z ≠ a.y := by
    rintro rfl
    by_cases old : Tag G a.X a.H T
    · have zt := old.closed x tx _ v e
      exact old.clear _ zt ⟨p,m,adj⟩
    have q := t.complete h.focus.rem h.focus.stable g f old
    exact q.clear h.focus.stable g f (mem_insert_self ..) ⟨p,m,adj⟩
  exact t.closed _ tx _ (mem_erase.mpr ⟨yn,v⟩) e

theorem Tag.no_charge (t : Tag G a.X a.U T) (tx : x ∈ T) : ¬ Charged G a x := by
  rintro ⟨_,_,_,m,e,_⟩
  exact t.clear _ tx ⟨_,m,e⟩

end BK9.Reverse

end

/-! ## Reverse.Reduction -/

section
/-! B reverse-006, conditional only on the indicated five-colour theorem. -/
open Finset
namespace BK9.Reverse
open K6Free
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D Q P R T E L J : Finset V} {x y z p q : V} {a b c d : Board V}

omit [Fintype V] in
theorem three_bound (k : G.IsNClique 3 T) (tx : x ∈ T)
    (n : ∀ v ∈ E, G.Adj x v → v ∈ T) :
    degIn G E x ≤ 2 ∧ (x ∈ E → 2 ≤ degIn G E x → T ⊆ E) := by
  have s : anchors G E x ⊆ T.erase x := fun _ h => mem_erase.mpr
    ⟨(mem_anchors.mp h).2.ne.symm,n _ (mem_anchors.mp h).1 (mem_anchors.mp h).2⟩
  have eq : (T.erase x).card = 2 := by rw [card_erase_of_mem tx,k.card_eq]
  refine ⟨(card_le_card s).trans eq.le,fun hx l => ?_⟩
  have u := eq_of_subset_of_card_le s (eq.le.trans l)
  have e : T.erase x ⊆ E := u ▸ (show anchors G E x ⊆ E from filter_subset ..)
  exact (insert_erase tx) ▸ insert_subset hx e

theorem Last.shape (l : Last G a b) (g : Minimum G) (f : G.CliqueFree 7) (n : Nested)
    (w : Play G b E) : Shape G b.J E := by
  classical
  have ref := l.reach.choose_spec.start_ready
  let C := E.filter (Charged G a)
  have paths := w.paths l.toDisplaced g f (show C ⊆ E from filter_subset ..)
    (fun _ hx => (mem_filter.mp hx).2)
  have cases' (v : V) (hv : v ∈ E) : Origin G a v ∨ Charged G a v :=
    or_iff_not_imp_right.mpr (l.origin g f n w hv)
  have close (T : Finset V) (ts : T ∈ tags G a.X a.U) (x : V) (xt : x ∈ T) :
      ∀ v ∈ E, G.Adj x v → v ∈ T :=
    fun _ hv e => (mem_tags.mp ts).reference xt (cases' _ hv) e g f ref
  constructor
  · intro x hx
    rcases cases' x hx with ⟨T,t,xt,_⟩|u
    · exact (three_bound (mem_tags.mp t).three xt (close T t x xt)).1
    have s : anchors G E x ⊆ anchors G C x := by
      intro y hy
      obtain ⟨h,e⟩ := mem_anchors.mp hy
      refine mem_anchors.mpr ⟨mem_filter.mpr ⟨h,?_⟩,e⟩
      rcases cases' y h with ⟨T,t,yt,_⟩|k
      · exact False.elim ((mem_tags.mp t).no_charge (close T t y yt _ hx e.symm) u)
      exact k
    exact (card_le_card s).trans (paths.1 x (mem_filter.mpr ⟨hx,u⟩))
  · intro S s h d
    have k : ¬ S ⊆ C := by
      intro v
      obtain ⟨x,hx,le⟩ := paths.2 S v h
      have := d x hx
      omega
    obtain ⟨x,hx,m⟩ := not_subset.mp k
    obtain ⟨T,t,xt,_⟩ := (cases' _ (s hx)).resolve_right (fun z => m (mem_filter.mpr ⟨s hx,z⟩))
    have ct := (mem_tags.mp t).three
    exact ⟨T,(three_bound ct xt (fun y hy => close T t x xt y (s hy))).2 hx (d _ hx),ct⟩
  intro Q s c v h adj
  have k : ¬ Q ⊆ C := fun u => paths.no_clique u c.card_eq.ge (fun _ a _ b => c.isClique a b)
  obtain ⟨x,hx,m⟩ := not_subset.mp k
  obtain ⟨T,t,xt,S,lab⟩ := (cases' _ (s hx)).resolve_right (fun z => m (mem_filter.mpr ⟨s hx,z⟩))
  have eq : Q = T := by
    refine eq_of_subset_of_card_le ?_ (by rw [lab.three.card_eq,c.card_eq])
    intro y hy
    by_cases e : x = y
    · exact e ▸ xt
    exact close T t x xt y (s hy) (c.isClique hx hy e)
  subst Q
  obtain ⟨W,hW,ll⟩ := (l.reach.agree.labels S).mp ⟨T,t,lab⟩
  have dj : Disjoint b.J W := by
    apply disjoint_left.mpr
    intro y hy hw
    have u : y ∈ b.H.erase b.y := (mem_tags.mp hW).sub hw
    rw [Board.opened (b := b) l.reach.ready.focus.rem] at u
    exact mem_compl.mp u hy
  exact lab.no_common ll f (s.trans w.opt.menu.sub) dj h adj

theorem minimum_seven_of_nested (n : Nested) (g : Minimum G) : ∃ Q, G.IsNClique 7 Q := by
  by_contra! f
  obtain ⟨a,r⟩ := g.ready f
  obtain ⟨b,l⟩ := r.last
  obtain ⟨E,w⟩ := l.reach.ready.play g f (l.toTop.clear g f n).2
  exact w.opt.menu.impossible n (l.shape g f n w)

theorem reduction_of_nested (n : Nested) : Reduction :=
  fun _ _ _ _ _ g => minimum_seven_of_nested n g

end BK9.Reverse

end

/-! ## Branch.Basic -/

section
/-! B nested-013. Edges are sets, as in the A-021 audit. Only the
ordinary graph case of the conclusion is needed by B reverse-006. -/
open Finset
namespace BK9.Branch
open Hyper
variable {V : Type} [DecidableEq V] {E F : Finset (Finset V)} {x y z w : V}

def Two (E : Finset (Finset V)) (S : Finset V) (v : V) : Prop :=
  ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ OAdj E v x ∧ OAdj E v y

def Triangle (E : Finset (Finset V)) (S : Finset V) : Prop :=
  ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, OAdj E x y ∧ OAdj E x z ∧ OAdj E y z

structure Chain (E : Finset (Finset V)) : Prop where
  two : ∀ {p x y z}, High E p → High E x → High E y → High E z →
    OAdj E p x → OAdj E p y → OAdj E p z → x ≠ y → x ≠ z → y ≠ z → False
  fan : ∀ {x y z w}, High E x → High E y → High E z →
    OAdj E x y → OAdj E x z → OAdj E y z →
    OAdj E w x → OAdj E w y → OAdj E w z → False
  cycles : ∀ S : Finset V, S.Nonempty → (∀ x ∈ S, High E x) →
    (∀ x ∈ S, Two E S x) → Triangle E S

structure Bound (E : Finset (Finset V)) : Prop where
  wf : WF E
  ncol : ¬ HCol E 5
  exR : ∃ v, Rem E 5 v
  deg6 : ∀ v, Rem E 5 v → hdeg E v ≤ 6

structure Hyp (E : Finset (Finset V)) : Prop extends Bound E where
  chain : Chain E

def Ind (E : Finset (Finset V)) : Prop :=
  ∀ F : Finset (Finset V), (verts F).card < (verts E).card → Hyp F → HasK6 F

def Five : Prop := ∀ (V : Type) [DecidableEq V] [Fintype V] (E : Finset (Finset V)),
  Hyp E → HasK6 E

theorem Chain.transfer (k : Chain E) (hi : ∀ x, High F x → High E x)
    (edge : ∀ x y, High F x → High F y → OAdj F x y → OAdj E x y)
    (fan : ∀ x y z w, High F x → High F y → High F z →
     OAdj F x y → OAdj F x z → OAdj F y z →
     OAdj F w x → OAdj F w y → OAdj F w z → False) : Chain F := by
  refine ⟨?_,fun h i j => fan _ _ _ _ h i j,?_⟩
  · intro p x y z hp hx hy hz a b c
    exact k.two (hi _ hp) (hi _ hx) (hi _ hy) (hi _ hz)
      (edge _ _ hp hx a) (edge _ _ hp hy b) (edge _ _ hp hz c)
  · intro S n h u
    have l : ∀ x ∈ S, Two E S x := by
      intro x hx
      obtain ⟨y,hy,z,hz,ne,xy,xz⟩ := u x hx
      exact ⟨y,hy,z,hz,ne,edge _ _ (h x hx) (h y hy) xy,edge _ _ (h x hx) (h z hz) xz⟩
    have back : ∀ x ∈ S, ∀ y ∈ S, OAdj E x y → OAdj F x y := by
      intro x hx y hy xy
      obtain ⟨p,hp,q,hq,ne,a,b⟩ := u x hx
      by_cases e : p = y
      · exact e ▸ a
      by_cases d : q = y
      · exact d ▸ b
      have m := h x hx
      exact False.elim (k.two (hi _ m) (hi _ (h p hp)) (hi _ (h q hq)) (hi _ (h y hy))
        (edge _ _ m (h p hp) a) (edge _ _ m (h q hq) b) xy ne e d)
    obtain ⟨x,hx,y,hy,z,hz,p,q,r⟩ := k.cycles S n (fun _ v => hi _ (h _ v)) l
    exact ⟨x,hx,y,hy,z,hz,back _ hx _ hy p,back _ hx _ hz q,back _ hy _ hz r⟩

theorem Chain.mono (k : Chain E) (hi : ∀ x, High F x → High E x)
    (e : ∀ x y, High F x → OAdj F x y → OAdj E x y) : Chain F := by
  refine k.transfer hi (fun x y h _ => e x y h) ?_
  intro x y z w a b c p q r s t u
  exact k.fan (hi _ a) (hi _ b) (hi _ c) (e _ _ a p) (e _ _ a q) (e _ _ b r)
    (e _ _ a s.symm).symm (e _ _ b t.symm).symm (e _ _ c u.symm).symm

end BK9.Branch

end

/-! ## Branch.Bridge -/

section
/-! Transport ordinary adjacency and degree-six removability across the
edge-family encoding in lean-a021/K6Free/MatchingGraph. -/
open Finset
namespace BK9.Branch
open Hyper Reverse K6Free
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {J L : Finset V}

theorem edge_chain (k : Kernel G J L) (s : Shape G L (highs G L)) :
    Chain (edgeFam G L) := by
  have hi : ∀ v, High (edgeFam G L) v → v ∈ highs G L := by
    intro v h
    obtain ⟨d,r⟩ := (rem_edgeFam_iff k.bad).mp h.1
    exact mem_highs.mpr ⟨d,r,(hdeg_edgeFam d).symm.trans h.2⟩
  constructor
  · intro p x y z hp hx hy hz a b c i j l
    have m : ({x,y,z} : Finset V) ⊆ anchors G (highs G L) p := by
      exact insert_subset (mem_anchors.mpr ⟨hi _ hx,(oadj_edgeFam_iff.mp a).2.2⟩)
        (insert_subset (mem_anchors.mpr ⟨hi _ hy,(oadj_edgeFam_iff.mp b).2.2⟩)
        (singleton_subset_iff.mpr (mem_anchors.mpr ⟨hi _ hz,(oadj_edgeFam_iff.mp c).2.2⟩)))
    have h := (card_le_card m).trans (s.degree _ (hi _ hp))
    rw [card_insert_of_notMem (by simp [i,j]),card_pair l] at h
    contradiction
  · intro x y z w hx hy hz a b c d e f
    have t : G.IsNClique 3 {x,y,z} := by
      have q : G.IsNClique 1 {z} := ⟨by simp,card_singleton _⟩
      have r := q.insert (fun v hv => show G.Adj y v from
        (mem_singleton.mp hv) ▸ (oadj_edgeFam_iff.mp c).2.2)
      apply r.insert
      intro u hu
      simp only [mem_insert,mem_singleton] at hu
      rcases hu with rfl|rfl
      · exact (oadj_edgeFam_iff.mp a).2.2
      exact (oadj_edgeFam_iff.mp b).2.2
    apply s.apart _ (insert_subset (hi _ hx)
      (insert_subset (hi _ hy) (singleton_subset_iff.mpr (hi _ hz)))) t w
      (oadj_edgeFam_iff.mp d).1
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl
    · exact (oadj_edgeFam_iff.mp d).2.2
    · exact (oadj_edgeFam_iff.mp e).2.2
    exact (oadj_edgeFam_iff.mp f).2.2
  · intro S n u two
    have sub : S ⊆ highs G L := fun _ h => hi _ (u _ h)
    obtain ⟨Q,v,q⟩ := s.cycles S sub n (by
      intro x hx
      obtain ⟨y,hy,z,hz,i,b,c⟩ := two x hx
      have t : {y,z} ⊆ anchors G S x := insert_subset (mem_anchors.mpr
        ⟨hy,(oadj_edgeFam_iff.mp b).2.2⟩) (singleton_subset_iff.mpr (mem_anchors.mpr
        ⟨hz,(oadj_edgeFam_iff.mp c).2.2⟩))
      exact (card_pair i) ▸ card_le_card t)
    have e (x) (hx : x ∈ Q) (y) (hy : y ∈ Q) (ne : x ≠ y) : OAdj (edgeFam G L) x y :=
      oadj_edgeFam_iff.mpr ⟨(mem_highs.mp (sub (v hx))).1,(mem_highs.mp (sub (v hy))).1,
        q.isClique hx hy ne⟩
    obtain ⟨x,y,z,hx,hy,hz,xy,xz,yz⟩ := two_lt_card_iff.mp (by rw [q.card_eq]; decide : 2 < Q.card)
    exact ⟨x,v hx,y,v hy,z,v hz,e _ hx _ hy xy,e _ hx _ hz xz,e _ hy _ hz yz⟩

theorem nested_of_five (h : Five) : Nested := by
  intro V _ _ G _ J L k s
  obtain ⟨x,r⟩ := k.hole
  have m : Hyp (edgeFam G L) := by
    refine ⟨⟨wf_edgeFam _,fun hc => k.bad (colOn_of_hcol_edgeFam hc),
      ⟨x,(rem_edgeFam_iff k.bad).mpr (mem_removable.mp (k.restrict r))⟩,?_⟩,edge_chain k s⟩
    intro v hv
    have u := ((rem_edgeFam_iff k.bad).mp hv).1
    rw [hdeg_edgeFam u]
    exact k.high u
  obtain ⟨Q,q,c⟩ := h V _ m
  obtain ⟨sub,a⟩ := isNClique_of_oclique_edgeFam q c
  exact k.free Q (sub.trans k.sub) a

theorem reduction_of_five (h : Five) : Reduction := reduction_of_nested (nested_of_five h)

end BK9.Branch

end

/-! ## Branch.Patch -/

section
/-! Adapted from lean-a021/Hyper/CliqueSetup and Tails. A five-set in
which the three lows are universal allows a missing edge at the two highs. -/
open Finset
namespace BK9.Branch
open Hyper
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)}

theorem rem_deg (hM : Hyp E) {u : V} (hr : Rem E 5 u) : hdeg E u = 5 ∨ hdeg E u = 6 := by
  have h1 := le_hdeg_of_rem hM.wf hM.ncol hr
  have h2 := hM.deg6 u hr
  omega

/-- Five-set, or the larger clique in an induction step. -/
structure Patch (E : Finset (Finset V)) (Q : Finset V) : Prop where
  few : (Q.filter fun u => hdeg E u = 6).card ≤ 2
  full : ∀ u ∈ Q, hdeg E u = 5 → ∀ v ∈ Q, u ≠ v → ({u,v} : Finset V) ∈ E

theorem Hyp.patch (hM : Hyp E) {Q : Finset V} (hQ : OClique E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) (sz : 4 ≤ Q.card) : Patch E Q := by
  refine ⟨?_,fun u hu _ => hQ u hu⟩
  by_contra! h
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := two_lt_card_iff.mp h
  simp only [mem_filter] at ha hb hc
  obtain ⟨w,hw,ne⟩ := exists_mem_notMem_of_card_lt_card
    (s := {a,b,c}) (t := Q) (lt_of_le_of_lt card_le_three sz)
  simp only [mem_insert,mem_singleton,not_or] at ne
  have ed (x) (hx : x ∈ Q) (y) (hy : y ∈ Q) (n : x ≠ y) : OAdj E x y :=
    ⟨n,hQ x hx y hy n⟩
  exact hM.chain.fan (x := a) (y := b) (z := c) (w := w) ⟨hQr a ha.1,ha.2⟩
    ⟨hQr b hb.1,hb.2⟩ ⟨hQr c hc.1,hc.2⟩ (ed _ ha.1 _ hb.1 ab) (ed _ ha.1 _ hc.1 ac)
    (ed _ hb.1 _ hc.1 bc) (ed _ hw _ ha.1 ne.1) (ed _ hw _ hb.1 ne.2.1) (ed _ hw _ hc.1 ne.2.2)

/-- Three vertices of the clique include one of degree five. -/
theorem clique_low_of_card (hM : Hyp E) {Q : Finset V} (hQ : Patch E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) {K' : Finset V} (hK : K' ⊆ Q) (h3 : 3 ≤ K'.card) :
    ∃ u ∈ K', hdeg E u = 5 := by
  by_contra hno
  have hsub : K' ⊆ Q.filter fun u => hdeg E u = 6 := by
    intro u hu
    refine mem_filter.mpr ⟨hK hu, (rem_deg hM (hQr u (hK hu))).resolve_left fun h5 => ?_⟩
    exact hno ⟨u, hu, h5⟩
  have h1 := card_le_card hsub
  have h2 := hQ.few
  omega

/-- `Q` has at least three vertices of degree five. -/
theorem clique_three_low (hM : Hyp E) {Q : Finset V} (hQc : Q.card = 5) (hQ : Patch E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) : 3 ≤ (Q.filter fun u => hdeg E u = 5).card := by
  have h1 := hQ.few
  have h2 : (Q.filter fun u => ¬ hdeg E u = 5) ⊆ Q.filter fun u => hdeg E u = 6 := by
    intro u hu
    obtain ⟨huQ, hu5⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨huQ, (rem_deg hM (hQr u huQ)).resolve_left hu5⟩
  have h3 := card_le_card h2
  have h4 := card_filter_add_card_filter_not (s := Q) (fun u => hdeg E u = 5)
  omega

theorem rest_card {Q : Finset V} {u : V} (hu : u ∈ Q)
    (full : ∀ v ∈ Q, u ≠ v → ({u,v} : Finset V) ∈ E) :
    (qrest E Q u).card + Q.card = hdeg E u + 1 := by
  have hsub : qpairs Q u ⊆ E.filter fun e => u ∈ e := by
    intro g hg
    obtain ⟨u', hu', hne, rfl⟩ := mem_qpairs.mp hg
    exact mem_filter.mpr ⟨full u' hu' hne.symm, by simp⟩
  have h1 := card_sdiff_add_card_eq_card hsub
  have h2 := qpairs_card (Q := Q) hu
  unfold qrest hdeg
  omega

theorem patch_blocked (hM : Hyp E) {Q : Finset V} (hQc : Q.card = 5) (hQ : Patch E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) {E₁ : Finset (Finset V)} (h₁ : E₁ ⊆ E)
    (c : V → ℕ) {u : V} (hu : u ∈ Q) :
    2 ≤ (range 5 \ blockedAt E₁ Q c u).card ∧
      (hdeg E u = 5 → 4 ≤ (range 5 \ blockedAt E₁ Q c u).card) := by
  have hsub : blockedAt E₁ Q c u ⊆ range 5 := fun d hd => mem_range.mpr (mem_blockedAt.mp hd).1
  have l := card_sdiff_add_card_eq_card hsub
  rw [card_range] at l
  have bound (S : Finset V) (s : S ⊆ Q) (m : u ∈ S)
      (full : ∀ v ∈ S, u ≠ v → ({u,v} : Finset V) ∈ E) :
      (blockedAt E₁ Q c u).card + S.card ≤ hdeg E u + 1 := by
    have hsub : blockedAt E₁ Q c u ⊆
        ((E₁.filter fun e => e ∩ Q = {u}).image fun e => c (pick u e)) := by
      intro d hd
      obtain ⟨-, e, he, heQ, hall⟩ := mem_blockedAt.mp hd
      obtain ⟨hp1, hp2⟩ := pick_spec (hM.wf e (h₁ he)) (mem_of_inter_eq heQ)
      exact mem_image.mpr ⟨e, mem_filter.mpr ⟨he, heQ⟩, hall _ hp1 hp2⟩
    have hsub2 : (E₁.filter fun e => e ∩ Q = {u}) ⊆ qrest E S u := by
      intro e he
      obtain ⟨he, heQ⟩ := mem_filter.mp he
      refine mem_qrest_of_inter (h₁ he) ?_
      have t : e ∩ S ⊆ e ∩ Q := inter_subset_inter Subset.rfl s
      rw [heQ] at t
      exact Subset.antisymm t (singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_of_inter_eq heQ,m⟩))
    have h1 := card_le_card hsub
    have h2 : ((E₁.filter fun e => e ∩ Q = {u}).image fun e => c (pick u e)).card
        ≤ (E₁.filter fun e => e ∩ Q = {u}).card := card_image_le
    have h3 := card_le_card hsub2
    have h4 := rest_card m full
    omega
  by_cases d : hdeg E u = 5
  · have := bound Q Subset.rfl hu (hQ.full u hu d)
    omega
  let A := Q.filter fun v => hdeg E v = 5
  have sz : 3 ≤ A.card := clique_three_low hM hQc hQ hQr
  have n : u ∉ A := by simp [A,d]
  have k := bound (insert u A) (insert_subset hu (filter_subset ..)) (mem_insert_self ..) (by
    intro v hv ne
    obtain ⟨a,b⟩ := mem_filter.mp ((mem_insert.mp hv).resolve_left ne.symm)
    rw [pair_comm]
    exact hQ.full v a b u hu ne.symm)
  rw [card_insert_of_notMem n] at k
  have := hM.deg6 u (hQr u hu)
  omega

/-! ### Extension over the clique -/

/-- **Extension over the clique.**  Let `E₁ ⊆ E` and let `c` be a 5-colouring of the edges of
`E₁` that avoid `Q`.  If no colour is blocked at every vertex of `Q`, then `E₁` is 5-colourable. -/
theorem clique_extend (hM : Hyp E) {Q : Finset V} (hQc : Q.card = 5) (hQ : Patch E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) {E₁ : Finset (Finset V)} (h₁ : E₁ ⊆ E) {c : V → ℕ}
    (hc1 : ∀ v, c v < 5) (hc2 : ∀ e ∈ E₁, Disjoint e Q → ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b)
    (hno : ¬ ∃ d, d < 5 ∧ ∀ u ∈ Q, ∃ e ∈ E₁, e ∩ Q = {u} ∧ ∀ s ∈ e, s ≠ u → c s = d) :
    HCol E₁ 5 := by
  -- Hall's condition
  have hall : ∀ K' ⊆ Q, K'.card ≤ (K'.biUnion fun u => range 5 \ blockedAt E₁ Q c u).card := by
    intro K' hK
    have hle := card_le_card hK
    rw [hQc] at hle
    have hone : ∀ u ∈ K', (range 5 \ blockedAt E₁ Q c u).card
        ≤ (K'.biUnion fun u => range 5 \ blockedAt E₁ Q c u).card := fun u hu =>
      card_le_card (subset_biUnion_of_mem (fun u => range 5 \ blockedAt E₁ Q c u) hu)
    rcases Nat.lt_or_ge K'.card 5 with h5 | h5
    · rcases K'.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
      · simp
      · by_cases h3 : K'.card ≤ 2
        · have := hone u hu
          have := (patch_blocked hM hQc hQ hQr h₁ c (hK hu)).1
          have := hM.deg6 u (hQr u (hK hu))
          omega
        · obtain ⟨w, hw, hw5⟩ := clique_low_of_card hM hQ hQr hK (by omega)
          have := hone w hw
          have := (patch_blocked hM hQc hQ hQr h₁ c (hK hw)).2 hw5
          omega
    · have hKQ : K' = Q := eq_of_subset_of_card_le hK (by omega)
      rw [hKQ, hQc]
      have hsub : range 5 ⊆ Q.biUnion fun u => range 5 \ blockedAt E₁ Q c u := by
        intro d hd
        by_contra hnot
        refine hno ⟨d, mem_range.mp hd, fun u hu => ?_⟩
        by_contra hnb
        exact hnot (mem_biUnion.mpr ⟨u, hu, mem_sdiff.mpr ⟨hd, fun hb =>
          hnb (mem_blockedAt.mp hb).2⟩⟩)
      have := card_le_card hsub
      rw [card_range] at this
      exact this
  obtain ⟨γ, hγ1, hγ2⟩ := clique_sdr hall
  have hγ : ∀ u ∈ Q, γ u < 5 ∧ γ u ∉ blockedAt E₁ Q c u := by
    intro u hu
    have := hγ1 u hu
    simp only [mem_sdiff, mem_range] at this
    exact this
  refine ⟨fun v => if v ∈ Q then γ v else c v, fun v => ?_, fun e he => ?_⟩
  · by_cases hv : v ∈ Q
    · simp only [hv, ite_true]
      exact (hγ v hv).1
    · simp only [hv, ite_false]
      exact hc1 v
  · by_cases hd : Disjoint e Q
    · obtain ⟨a, ha, b, hb, hab⟩ := hc2 e he hd
      refine ⟨a, ha, b, hb, ?_⟩
      have haQ : a ∉ Q := fun h => disjoint_left.mp hd ha h
      have hbQ : b ∉ Q := fun h => disjoint_left.mp hd hb h
      simp only [haQ, hbQ, ite_false]
      exact hab
    · obtain ⟨u, hue, huQ⟩ := not_disjoint_iff.mp hd
      by_cases h2 : ∃ u' ∈ e, u' ∈ Q ∧ u' ≠ u
      · -- two clique vertices in the edge
        obtain ⟨u', hu'e, hu'Q, hne⟩ := h2
        refine ⟨u', hu'e, u, hue, ?_⟩
        simp only [hu'Q, huQ, ite_true]
        exact fun h => hne (hγ2 (mem_coe.mpr hu'Q) (mem_coe.mpr huQ) h)
      · -- the edge meets the clique only in `u`
        have h2' : ∀ x ∈ e, x ∈ Q → x = u := by
          intro x hx hxQ
          by_contra hxu
          exact h2 ⟨x, hx, hxQ, hxu⟩
        have heQ : e ∩ Q = {u} := by
          ext x
          simp only [mem_inter, mem_singleton]
          constructor
          · rintro ⟨hx, hxQ⟩
            exact h2' x hx hxQ
          · rintro rfl
            exact ⟨hue, huQ⟩
        obtain ⟨hp1, hp2⟩ := pick_spec (hM.wf e (h₁ he)) hue
        have hpQ : pick u e ∉ Q := fun h => hp2 (h2' _ hp1 h)
        by_cases hall' : ∀ s ∈ e, s ≠ u → c s = c (pick u e)
        · refine ⟨u, hue, pick u e, hp1, ?_⟩
          simp only [huQ, hpQ, ite_true, ite_false]
          intro h
          exact (hγ u huQ).2 (mem_blockedAt.mpr ⟨(hγ u huQ).1, e, he, heQ, fun s hs hsu =>
            (hall' s hs hsu).trans h.symm⟩)
        · have hex : ∃ s ∈ e, s ≠ u ∧ c s ≠ c (pick u e) := by
            by_contra hnex
            refine hall' fun s hs hsu => ?_
            by_contra hcs
            exact hnex ⟨s, hs, hsu, hcs⟩
          obtain ⟨s, hs, hsu, hcs⟩ := hex
          have hsQ : s ∉ Q := fun h => hsu (h2' s hs h)
          refine ⟨s, hs, pick u e, hp1, ?_⟩
          simp only [hsQ, hpQ, ite_false]
          exact hcs

/-- In every colouring of the edges avoiding `Q`, some colour is blocked at every vertex of `Q`. -/
theorem clique_blocked (hM : Hyp E) {Q : Finset V} (hQc : Q.card = 5) (hQ : Patch E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) {c : V → ℕ} (hc1 : ∀ v, c v < 5)
    (hc2 : ∀ e ∈ E, Disjoint e Q → ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b) :
    ∃ d, d < 5 ∧ ∀ u ∈ Q, ∃ e ∈ E, e ∩ Q = {u} ∧ ∀ s ∈ e, s ≠ u → c s = d := by
  by_contra hno
  exact hM.ncol (clique_extend hM hQc hQ hQr (Subset.refl E) hc1 hc2 hno)

/-- A 5-colouring of the edges avoiding `Q` exists. -/
theorem clique_exists_col (_hM : Hyp E) {Q : Finset V} (hQc : Q.card = 5)
    (hQr : ∀ u ∈ Q, Rem E 5 u) :
    ∃ c : V → ℕ, (∀ v, c v < 5) ∧ ∀ e ∈ E, Disjoint e Q → ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b := by
  have hne : Q.Nonempty := by
    rw [← card_pos]
    omega
  obtain ⟨u, hu⟩ := hne
  obtain ⟨c, hc1, hc2⟩ := hQr u hu
  exact ⟨c, hc1, fun e he hd => hc2 e (mem_del.mpr ⟨he, fun hue => disjoint_left.mp hd hue hu⟩)⟩

/-! ### The other edges at a clique vertex -/

/-- A vertex of `Q` of degree five lies in exactly one edge that is not a pair inside `Q`; that
edge meets `Q` only there. -/
theorem clique_low_edge (hM : Hyp E) {Q : Finset V} (hQc : Q.card = 5) (hQ : Patch E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) {u : V} (hu : u ∈ Q) (hlow : hdeg E u = 5) :
    ∃ e ∈ E, e ∩ Q = {u} ∧ ∀ g ∈ E, u ∈ g → g = e ∨ ∃ u' ∈ Q, u' ≠ u ∧ g = {u, u'} := by
  have hcard := rest_card hu (hQ.full u hu hlow)
  have h1 : (qrest E Q u).card = 1 := by omega
  obtain ⟨e, he⟩ := card_eq_one.mp h1
  obtain ⟨c, hc1, hc2⟩ := clique_exists_col hM hQc hQr
  obtain ⟨d, -, hd⟩ := clique_blocked hM hQc hQ hQr hc1 hc2
  obtain ⟨e', he', heQ', -⟩ := hd u hu
  have hee : e' = e := by
    have := mem_qrest_of_inter he' heQ'
    rw [he, mem_singleton] at this
    exact this
  refine ⟨e', he', heQ', fun g hg hug => ?_⟩
  rcases qrest_or (Q := Q) hg hug with h | h
  · rw [he, mem_singleton] at h
    exact Or.inl (h.trans hee.symm)
  · exact Or.inr h
theorem tails_rem (hM : Hyp E) {Q : Finset V} (hQr : ∀ u ∈ Q, Rem E 5 u) {s : V}
    (hs : s ∈ tails E Q) : Rem E 5 s := by
  obtain ⟨u, hu, h5, e, he, hQ, hse, hsu⟩ := mem_tails.mp hs
  exact rem_of_edge hM.wf hM.ncol (hQr u hu) h5.le he (mem_of_inter_eq hQ) hse hsu

/-- An edge meeting `Q` only in the low vertex `u` is the edge of `clique_low_edge`. -/
theorem tails_of_low (hM : Hyp E) {Q : Finset V} (hQc : Q.card = 5) (hQ : Patch E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) {u : V} (hu : u ∈ Q) (h5 : hdeg E u = 5) :
    ∃ e ∈ E, e ∩ Q = {u} ∧ (e.erase u).Nonempty ∧ e.erase u ⊆ tails E Q ∧
      (∀ g ∈ E, g ∩ Q = {u} → g = e) ∧
      ∀ g ∈ E, u ∈ g → g = e ∨ ∃ u' ∈ Q, u' ≠ u ∧ g = {u, u'} := by
  obtain ⟨e, he, heQ, huniq⟩ := clique_low_edge hM hQc hQ hQr hu h5
  have hue := mem_of_inter_eq heQ
  refine ⟨e, he, heQ, ?_, ?_, ?_, huniq⟩
  · rw [← card_pos, card_erase_of_mem hue]
    have := hM.wf e he
    omega
  · intro s hs
    exact mem_tails.mpr ⟨u, hu, h5, e, he, heQ, (mem_erase.mp hs).2, (mem_erase.mp hs).1⟩
  · intro g hg hgQ
    rcases huniq g hg (mem_of_inter_eq hgQ) with h | ⟨u', hu', hne, rfl⟩
    · exact h
    · exfalso
      have : u' ∈ ({u, u'} : Finset V) ∩ Q := mem_inter.mpr ⟨by simp, hu'⟩
      rw [hgQ, mem_singleton] at this
      exact hne this

theorem tails_nonempty (hM : Hyp E) {Q : Finset V} (hQc : Q.card = 5) (hQ : Patch E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) : (tails E Q).Nonempty := by
  have h3 := clique_three_low hM hQc hQ hQr
  obtain ⟨u, hu⟩ : (Q.filter fun u => hdeg E u = 5).Nonempty := by
    rw [← card_pos]
    omega
  obtain ⟨huQ, h5⟩ := mem_filter.mp hu
  obtain ⟨e, -, -, ⟨s, hs⟩, hsub, -, -⟩ := tails_of_low hM hQc hQ hQr huQ h5
  exact ⟨s, hsub hs⟩

/-- In every 5-colouring of the edges avoiding `Q`, the tails have one colour, which is blocked
at every vertex of `Q`. -/
theorem tails_mono (hM : Hyp E) {Q : Finset V} (hQc : Q.card = 5) (hQ : Patch E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) {c : V → ℕ} (hc1 : ∀ v, c v < 5)
    (hc2 : ∀ e ∈ E, Disjoint e Q → ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b) :
    ∃ d, d < 5 ∧ (∀ s ∈ tails E Q, c s = d) ∧
      ∀ u ∈ Q, ∃ e ∈ E, e ∩ Q = {u} ∧ ∀ s ∈ e, s ≠ u → c s = d := by
  obtain ⟨d, hd, hall⟩ := clique_blocked hM hQc hQ hQr hc1 hc2
  refine ⟨d, hd, fun s hs => ?_, hall⟩
  obtain ⟨u, hu, h5, e, he, heQ, hse, hsu⟩ := mem_tails.mp hs
  obtain ⟨e', he', he'Q, hcol⟩ := hall u hu
  obtain ⟨e₀, -, -, -, -, key, -⟩ := tails_of_low hM hQc hQ hQr hu h5
  have h1 := key e he heQ
  have h2 := key e' he' he'Q
  rw [h1] at hse
  rw [h2] at hcol
  exact hcol s hse hsu

end BK9.Branch

end

/-! ## Branch.Many -/

section
/-! Reduction with at least two tails, adapted from lean-a021/Hyper/CliqueMany. -/
open Finset
namespace BK9.Branch
open Hyper
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)}

theorem b1_wf (hM : Hyp E) {Q : Finset V} (h2 : 2 ≤ (tails E Q).card) : WF (b1_J E Q) := by
  intro e he
  rcases b1_mem_J.mp he with rfl | ⟨he, -⟩
  · exact h2
  · exact hM.wf e he

theorem b1_ncol (hM : Hyp E) {Q : Finset V} (hQc : Q.card = 5) (hQ : Patch E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) : ¬ HCol (b1_J E Q) 5 := by
  rintro ⟨c, hc1, hc2⟩
  obtain ⟨d, -, hd, -⟩ := tails_mono hM hQc hQ hQr hc1
    (fun e he hdis => hc2 e (b1_mem_J.mpr (Or.inr ⟨he, hdis⟩)))
  obtain ⟨a, ha, b, hb, hab⟩ := hc2 _ (b1_mem_J.mpr (Or.inl rfl))
  exact hab ((hd a ha).trans (hd b hb).symm)

theorem b1_rem_tail (hM : Hyp E) {Q : Finset V} (hQc : Q.card = 5)
    (hQr : ∀ u ∈ Q, Rem E 5 u) {s : V} (hs : s ∈ tails E Q) : Rem (b1_J E Q) 5 s := by
  obtain ⟨c, hc1, hc2⟩ := clique_exists_col hM hQc hQr
  refine ⟨c, hc1, fun e he => ?_⟩
  obtain ⟨heJ, hse⟩ := mem_del.mp he
  rcases b1_mem_J.mp heJ with rfl | ⟨he, hdis⟩
  · exact absurd hs hse
  · exact hc2 e he hdis

/-! ### Step 4: lifting -/

/-- A vertex removable in `J` is removable in `E`. -/
theorem b1_lift (hM : Hyp E) {Q : Finset V} (hQc : Q.card = 5) (hQ : Patch E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) {w : V} (hw : Rem (b1_J E Q) 5 w) : Rem E 5 w := by
  obtain ⟨c, hc1, hc2⟩ := hw
  refine clique_extend hM hQc hQ hQr (E₁ := del E w) (fun e he => (mem_del.mp he).1) hc1 ?_ ?_
  · intro e he hdis
    obtain ⟨heE, hwe⟩ := mem_del.mp he
    exact hc2 e (mem_del.mpr ⟨b1_mem_J.mpr (Or.inr ⟨heE, hdis⟩), hwe⟩)
  · rintro ⟨d, -, hd⟩
    have key : ∀ s ∈ tails E Q, c s = d ∧ s ≠ w := by
      intro s hs
      obtain ⟨u, hu, h5, e, he, heQ, hse, hsu⟩ := mem_tails.mp hs
      obtain ⟨e', he', he'Q, hcol⟩ := hd u hu
      obtain ⟨he'E, hwe'⟩ := mem_del.mp he'
      obtain ⟨e₀, -, -, -, -, uniq, -⟩ := tails_of_low hM hQc hQ hQr hu h5
      have h1 : e = e₀ := uniq e he heQ
      have h2 : e' = e₀ := uniq e' he'E he'Q
      have hse' : s ∈ e' := by
        rw [h2, ← h1]
        exact hse
      exact ⟨hcol s hse' hsu, fun h : s = w => hwe' (h ▸ hse')⟩
    have hwS : w ∉ tails E Q := fun h => (key w h).2 rfl
    obtain ⟨a, ha, b, hb, hab⟩ := hc2 _ (mem_del.mpr ⟨b1_mem_J.mpr (Or.inl rfl), hwS⟩)
    exact hab ((key a ha).1.trans (key b hb).1.symm)

theorem b1_pair_false (hM : Hyp E) {Q : Finset V} (hQc : Q.card = 5) (hQ : Patch E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) {p q : V} (hS : tails E Q = {p, q})
    (hp : hdeg E p ≤ hdeg (b1_J E Q) p) (hq : hdeg E q ≤ hdeg (b1_J E Q) q) : False := by
  have h3 := clique_three_low hM hQc hQ hQr
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ :=
    two_lt_card_iff.mp (by omega : 2 < (Q.filter fun u => hdeg E u = 5).card)
  simp only [mem_filter] at ha hb hc
  have hedge : ∀ u ∈ Q, hdeg E u = 5 →
      (∃ e ∈ E, e ∩ Q = {u} ∧ p ∈ e) ∨ (∃ e ∈ E, e ∩ Q = {u} ∧ q ∈ e) := by
    intro u hu h5
    obtain ⟨e, he, heQ, ⟨s, hs⟩, hsub, -, -⟩ := tails_of_low hM hQc hQ hQr hu h5
    have hsS := hsub hs
    rw [hS, mem_insert, mem_singleton] at hsS
    have hse := (mem_erase.mp hs).2
    rcases hsS with h | h
    · exact Or.inl ⟨e, he, heQ, h ▸ hse⟩
    · exact Or.inr ⟨e, he, heQ, h ▸ hse⟩
  have hshare : ∀ x ∈ tails E Q, hdeg E x ≤ hdeg (b1_J E Q) x → ∀ u ∈ Q, ∀ u' ∈ Q, u ≠ u' →
      (∃ e ∈ E, e ∩ Q = {u} ∧ x ∈ e) → (∃ e ∈ E, e ∩ Q = {u'} ∧ x ∈ e) → False := by
    rintro x hx hx6 u hu u' hu' hne ⟨e, he, heQ, hxe⟩ ⟨e', he', heQ', hxe'⟩
    have hee : e ≠ e' := by
      rintro rfl
      rw [heQ] at heQ'
      exact hne (singleton_injective heQ')
    have h1 := b1_hdeg_two (Q := Q) he he' hee hxe hxe'
      (fun hdis => disjoint_left.mp hdis (mem_of_inter_eq heQ) hu)
      (fun hdis => disjoint_left.mp hdis (mem_of_inter_eq heQ') hu')
    have h2 := hM.deg6 x (tails_rem hM hQr hx)
    omega
  have hpS : p ∈ tails E Q := by
    rw [hS]
    simp
  have hqS : q ∈ tails E Q := by
    rw [hS]
    simp
  have Pp := hshare p hpS hp
  have Pq := hshare q hqS hq
  rcases hedge a ha.1 ha.2 with h1 | h1 <;> rcases hedge b hb.1 hb.2 with h2 | h2 <;>
    rcases hedge c hc.1 hc.2 with h3 | h3
  all_goals first
    | exact Pp a ha.1 b hb.1 hab h1 h2
    | exact Pp a ha.1 c hc.1 hac h1 h3
    | exact Pp b hb.1 c hc.1 hbc h2 h3
    | exact Pq a ha.1 b hb.1 hab h1 h2
    | exact Pq a ha.1 c hc.1 hac h1 h3
    | exact Pq b hb.1 c hc.1 hbc h2 h3

theorem b1_mhyp (hM : Hyp E) {Q : Finset V} (hQc : Q.card = 5) (hQ : Patch E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) (h2 : 2 ≤ (tails E Q).card) : Hyp (b1_J E Q) := by
  have lift6 : ∀ v, Rem (b1_J E Q) 5 v → hdeg (b1_J E Q) v = 6 →
      Rem E 5 v ∧ hdeg E v = 6 := by
    intro v hr h6
    have hr' := b1_lift hM hQc hQ hQr hr
    have h1 := hM.deg6 v hr'
    have h2 := b1_hdeg_le (E := E) (Q := Q) v
    exact ⟨hr', by omega⟩
  refine ⟨⟨b1_wf hM h2, b1_ncol hM hQc hQ hQr, ?_, ?_⟩, ?_⟩
  · obtain ⟨s, hs⟩ := tails_nonempty hM hQc hQ hQr
    exact ⟨s, b1_rem_tail hM hQc hQr hs⟩
  · intro v hr
    exact (b1_hdeg_le v).trans (hM.deg6 v (b1_lift hM hQc hQ hQr hr))
  · let J := b1_J E Q
    have hi (x : V) (h : High J x) : High E x := lift6 _ h.1 h.2
    have old (x y : V) (a : High J x) (b : High J y) (e : OAdj J x y) : OAdj E x y := by
      rcases b1_mem_J.mp e.2 with h | h
      · exact False.elim (b1_pair_false hM hQc hQ hQr h.symm
          ((hi x a).2.trans a.2.symm).le ((hi y b).2.trans b.2.symm).le)
      exact ⟨e.1,h.1⟩
    have chk (w x y z : V) (a : High J x) (b : High J y) (c : High J z)
        (xy : OAdj J x y) (xz : OAdj J x z) (yz : OAdj J y z)
        (wx : OAdj J w x) (wy : OAdj J w y) (wz : OAdj J w z) : OAdj E w x := by
      rcases b1_mem_J.mp wx.2 with s | s
      · have wr := tails_rem hM hQr (show w ∈ tails E Q by rw [← s]; simp)
        have wd := le_hdeg_of_rem (b1_wf hM h2) (b1_ncol hM hQc hQ hQr)
          (b1_rem_tail hM hQc hQr (show w ∈ tails E Q by rw [← s]; simp))
        have drop : ¬ hdeg E w ≤ hdeg J w := fun l =>
          b1_pair_false hM hQc hQ hQr s.symm l ((hi x a).2.trans a.2.symm).le
        have ub := hM.deg6 w wr
        have wh : High E w := ⟨wr,by unfold J at drop; omega⟩
        have t : OAdj E w y := by
          rcases b1_mem_J.mp wy.2 with u | u
          · exact False.elim (xy.1 (b2_pair_inj wx.1.symm (s.trans u.symm)))
          exact ⟨wy.1,u.1⟩
        exact False.elim (hM.chain.two (hi _ b) (hi _ a) (hi _ c) wh
          (old _ _ a b xy).symm (old _ _ b c yz) t.symm xz.1 wx.1.symm wz.1.symm)
      exact ⟨wx.1,s.1⟩
    apply hM.chain.transfer hi old
    intro x y z w a b c p q r s t u
    exact hM.chain.fan (hi _ a) (hi _ b) (hi _ c) (old _ _ a b p) (old _ _ a c q)
      (old _ _ b c r) (chk _ _ _ _ a b c p q r s t u)
      (chk _ _ _ _ b a c p.symm r q t s u) (chk _ _ _ _ c a b q.symm r.symm p u s t)

theorem b1_verts_lt (hM : Hyp E) {Q : Finset V} (hQc : Q.card = 5) (hQ : Patch E Q) (hQr : ∀ u ∈ Q, Rem E 5 u) :
    (verts (b1_J E Q)).card < (verts E).card := by
  obtain ⟨u, hu, l⟩ := clique_low_of_card hM hQ hQr (Subset.refl _) (by omega)
  obtain ⟨u', hu', hne⟩ := exists_mem_ne (by omega : 1 < Q.card) u
  refine card_lt_card ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨e, he, hxe⟩ := mem_verts.mp hx
    rcases b1_mem_J.mp he with rfl | ⟨he, -⟩
    · obtain ⟨-, -, -, e, he, -, hxe', -⟩ := mem_tails.mp hxe
      exact mem_verts.mpr ⟨e, he, hxe'⟩
    · exact mem_verts.mpr ⟨e, he, hxe⟩
  · intro hsub
    have hmem : u ∈ verts (b1_J E Q) :=
      hsub (mem_verts.mpr ⟨{u, u'}, hQ.full u hu l u' hu' hne.symm, by simp⟩)
    obtain ⟨e, he, hue⟩ := mem_verts.mp hmem
    exact b1_notMem_of_mem_J he hu hue

/-! ### Step 9: the six-clique of `J` consists of removable vertices -/
theorem b1_all_rem {G : Finset (Finset V)} (hMG : Hyp G) {K : Finset V} (hKc : K.card = 6)
    (hK : OClique G K) {w : V} (hw : w ∈ K) (hr : Rem G 5 w) : ∀ x ∈ K, Rem G 5 x := by
  classical
  have hNc : (K.filter fun x => ¬ Rem G 5 x).card ≤ 1 := by
    rw [card_le_one]
    intro a ha b hb
    simp only [mem_filter] at ha hb
    by_contra hab
    have haw : a ≠ w := by
      rintro rfl
      exact ha.2 hr
    have hbw : b ≠ w := by
      rintro rfl
      exact hb.2 hr
    rcases b1_mates hMG.wf hKc hK hw hr (hMG.deg6 w hr) ha.1 hb.1 haw hbw hab with h | h
    · exact ha.2 h
    · exact hb.2 h
  have hsum := card_filter_add_card_filter_not (s := K) (fun x => Rem G 5 x)
  have hRK : (K.filter fun x => Rem G 5 x) ⊆ K := filter_subset _ _
  have hRcl : OClique G (K.filter fun x => Rem G 5 x) := fun u hu v hv huv =>
    hK u (hRK hu) v (hRK hv) huv
  have hRr : ∀ u ∈ K.filter fun x => Rem G 5 x, Rem G 5 u := fun u hu => (mem_filter.mp hu).2
  obtain ⟨r, hrR, hr5⟩ := clique_low_of_card hMG (hMG.patch hRcl hRr (by omega)) hRr (Subset.refl _) (by omega)
  intro x hx
  by_cases hxr : x = r
  · subst hxr
    exact hRr x hrR
  · exact rem_of_edge hMG.wf hMG.ncol (hRr r hrR) hr5.le (hK r (hRK hrR) x hx (Ne.symm hxr))
      (by simp) (by simp) hxr

/-! ### Step 10: colouring `E` -/

/-- Six removable vertices of `E`, every pair of which except `{w, z}` is an edge while `{w, z}`
is not, give a 5-colouring of `E`. -/
theorem b1_colour (hM : Hyp E) {K : Finset V} (hKc : K.card = 6) {w z : V} (hw : w ∈ K)
    (hz : z ∈ K) (hwz : w ≠ z) (hnE : ({w, z} : Finset V) ∉ E)
    (hpair : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → ({u, v} : Finset V) ≠ {w, z} → ({u, v} : Finset V) ∈ E)
    (hKr : ∀ x ∈ K, Rem E 5 x) : HCol E 5 := by
  classical
  have hpair' : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → ¬ (u = w ∧ v = z) → ¬ (u = z ∧ v = w) →
      ({u, v} : Finset V) ∈ E := by
    intro u hu v hv huv h1 h2
    refine hpair u hu v hv huv fun heq => ?_
    have hu' : u ∈ ({w, z} : Finset V) := by
      rw [← heq]
      simp
    have hv' : v ∈ ({w, z} : Finset V) := by
      rw [← heq]
      simp
    rw [mem_insert, mem_singleton] at hu' hv'
    rcases hu' with hu' | hu' <;> rcases hv' with hv' | hv'
    · exact huv (hu'.trans hv'.symm)
    · exact h1 ⟨hu', hv'⟩
    · exact h2 ⟨hu', hv'⟩
    · exact huv (hu'.trans hv'.symm)
  -- the four other vertices
  obtain ⟨F, hFdef⟩ : ∃ F : Finset V, F = (K.erase w).erase z := ⟨_, rfl⟩
  have hFmem : ∀ x, x ∈ F ↔ x ∈ K ∧ x ≠ w ∧ x ≠ z := by
    intro x
    rw [hFdef, mem_erase, mem_erase]
    tauto
  have hFc : F.card = 4 := by
    rw [hFdef, card_erase_of_mem (mem_erase.mpr ⟨hwz.symm, hz⟩), card_erase_of_mem hw, hKc]
  have hKcase : ∀ x ∈ K, x = w ∨ x = z ∨ x ∈ F := by
    intro x hx
    by_cases h1 : x = w
    · exact Or.inl h1
    · by_cases h2 : x = z
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ((hFmem x).mpr ⟨hx, h1, h2⟩))
  -- the two five-cliques
  have hKz : OClique E (K.erase z) := by
    intro u hu v hv huv
    obtain ⟨huz, huK⟩ := mem_erase.mp hu
    obtain ⟨hvz, hvK⟩ := mem_erase.mp hv
    exact hpair' u huK v hvK huv (fun h => hvz h.2) (fun h => huz h.1)
  have hKw : OClique E (K.erase w) := by
    intro u hu v hv huv
    obtain ⟨huw, huK⟩ := mem_erase.mp hu
    obtain ⟨hvw, hvK⟩ := mem_erase.mp hv
    exact hpair' u huK v hvK huv (fun h => huw h.1) (fun h => hvw h.2)
  have hKzc : (K.erase z).card = 5 := by rw [card_erase_of_mem hz, hKc]
  have hKwc : (K.erase w).card = 5 := by rw [card_erase_of_mem hw, hKc]
  have hFcl : OClique E F := by
    intro u hu v hv huv
    obtain ⟨huK, huw, -⟩ := (hFmem u).mp hu
    obtain ⟨hvK, hvw, -⟩ := (hFmem v).mp hv
    exact hKw u (mem_erase.mpr ⟨huw, huK⟩) v (mem_erase.mpr ⟨hvw, hvK⟩) huv
  have hFr : ∀ f ∈ F, Rem E 5 f := fun f hf => hKr f ((hFmem f).mp hf).1
  have hdw := hM.deg6 w (hKr w hw)
  have hdz := hM.deg6 z (hKr z hz)
  -- the edges through `w` or `z` that avoid `F`
  obtain ⟨X, hXdef⟩ : ∃ X : Finset (Finset V),
      X = E.filter (fun g => (w ∈ g ∨ z ∈ g) ∧ ∀ x ∈ g, x ∈ K → x = w ∨ x = z) := ⟨_, rfl⟩
  have hXmem : ∀ g, g ∈ X ↔ g ∈ E ∧ (w ∈ g ∨ z ∈ g) ∧ ∀ x ∈ g, x ∈ K → x = w ∨ x = z := by
    intro g
    rw [hXdef, mem_filter]
  have hXc : X.card ≤ 4 := by
    have hsub : X ⊆ qrest E (K.erase z) w ∪ qrest E (K.erase w) z := by
      intro g hg
      obtain ⟨hgE, hwz', hall⟩ := (hXmem g).mp hg
      rcases hwz' with h | h
      · refine mem_union_left _ (mem_qrest.mpr ⟨hgE, h, fun u' hu' hne heq => ?_⟩)
        obtain ⟨hu'z, hu'K⟩ := mem_erase.mp hu'
        have hu'g : u' ∈ g := by
          rw [heq]
          simp
        rcases hall u' hu'g hu'K with h' | h'
        · exact hne h'
        · exact hu'z h'
      · refine mem_union_right _ (mem_qrest.mpr ⟨hgE, h, fun u' hu' hne heq => ?_⟩)
        obtain ⟨hu'w, hu'K⟩ := mem_erase.mp hu'
        have hu'g : u' ∈ g := by
          rw [heq]
          simp
        rcases hall u' hu'g hu'K with h' | h'
        · exact hu'w h'
        · exact hne h'
    have h1 := qrest_card hKz (mem_erase.mpr ⟨hwz, hw⟩)
    have h2 := qrest_card hKw (mem_erase.mpr ⟨hwz.symm, hz⟩)
    have h3 := (card_le_card hsub).trans (card_union_le _ _)
    omega
  -- each such edge has a member other than `w`, `z`
  have ht : ∀ g ∈ X, ∃ t, t ∈ g ∧ t ≠ w ∧ t ≠ z := by
    intro g hg
    obtain ⟨hgE, -, -⟩ := (hXmem g).mp hg
    by_contra hno
    have hsub : g ⊆ {w, z} := by
      intro t ht
      rw [mem_insert, mem_singleton]
      by_cases h : t = w
      · exact Or.inl h
      · by_cases h' : t = z
        · exact Or.inr h'
        · exact absurd ⟨t, ht, h, h'⟩ hno
    have hcard := hM.wf g hgE
    have hgeq : g = {w, z} := eq_of_subset_of_card_le hsub (by
      rw [card_pair hwz]
      exact hcard)
    exact hnE (hgeq ▸ hgE)
  have : Nonempty V := ⟨w⟩
  choose! t ht1 ht2 ht3 using ht
  obtain ⟨c₀, hc1, hc2⟩ := hKr w hw
  -- the colour of `w` and `z`
  obtain ⟨α, hα, hαn⟩ : ∃ α ∈ range 5, α ∉ X.image (fun g => c₀ (t g)) := by
    apply exists_mem_notMem_of_card_lt_card
    rw [card_range]
    exact lt_of_le_of_lt card_image_le (by omega)
  rw [mem_range] at hα
  -- the lists of the vertices of `F`
  obtain ⟨L, hLdef⟩ : ∃ L : V → Finset ℕ, ∀ f, L f = ((range 5).erase α) \
      ((E.filter fun g => g ∩ K = {f}).image fun g => c₀ (pick f g)) := ⟨_, fun _ => rfl⟩
  have hLc : ∀ f ∈ F, 9 ≤ (L f).card + hdeg E f := by
    intro f hf
    obtain ⟨hfK, hfw, hfz⟩ := (hFmem f).mp hf
    have hsub : qpairs K f ∪ (E.filter fun g => g ∩ K = {f}) ⊆ E.filter fun e => f ∈ e := by
      intro g hg
      rcases mem_union.mp hg with h | h
      · obtain ⟨u', hu', hne, rfl⟩ := mem_qpairs.mp h
        exact mem_filter.mpr ⟨hpair' f hfK u' hu' hne.symm (fun h => hfw h.1)
          (fun h => hfz h.1), by simp⟩
      · obtain ⟨hgE, hgK⟩ := mem_filter.mp h
        exact mem_filter.mpr ⟨hgE, mem_of_inter_eq hgK⟩
    have hdisj : Disjoint (qpairs K f) (E.filter fun g => g ∩ K = {f}) := by
      rw [disjoint_left]
      intro g hg hg'
      obtain ⟨u', hu', hne, rfl⟩ := mem_qpairs.mp hg
      have hgK := (mem_filter.mp hg').2
      have hmem : u' ∈ ({f, u'} : Finset V) ∩ K := mem_inter.mpr ⟨by simp, hu'⟩
      rw [hgK, mem_singleton] at hmem
      exact hne hmem
    have h1 := card_le_card hsub
    rw [card_union_of_disjoint hdisj] at h1
    have h2 := qpairs_card (Q := K) hfK
    have h3 : ((E.filter fun g => g ∩ K = {f}).image fun g => c₀ (pick f g)).card
        ≤ (E.filter fun g => g ∩ K = {f}).card := card_image_le
    have h4 := le_card_sdiff ((E.filter fun g => g ∩ K = {f}).image fun g => c₀ (pick f g))
      ((range 5).erase α)
    rw [card_erase_of_mem (mem_range.mpr hα), card_range] at h4
    have h5 : hdeg E f = (E.filter fun e => f ∈ e).card := rfl
    rw [hLdef f]
    omega
  -- Hall's condition
  have hall : ∀ K' ⊆ F, K'.card ≤ (K'.biUnion L).card := by
    intro K' hK'
    have hle := card_le_card hK'
    rw [hFc] at hle
    have hone : ∀ u ∈ K', (L u).card ≤ (K'.biUnion L).card := fun u hu =>
      card_le_card (subset_biUnion_of_mem L hu)
    rcases K'.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
    · simp
    · by_cases h3 : K'.card ≤ 3
      · have := hone u hu
        have := hLc u (hK' hu)
        have := hM.deg6 u (hFr u (hK' hu))
        omega
      · obtain ⟨x, hx, hx5⟩ := clique_low_of_card hM (hM.patch hFcl hFr (by omega)) hFr hK' (by omega)
        have := hone x hx
        have := hLc x (hK' hx)
        omega
  obtain ⟨γ, hγ1, hγ2⟩ := clique_sdr hall
  have hγ : ∀ f ∈ F, γ f < 5 ∧ γ f ≠ α ∧ ∀ g ∈ E, g ∩ K = {f} → c₀ (pick f g) ≠ γ f := by
    intro f hf
    have hmem := hγ1 f hf
    rw [hLdef f, mem_sdiff, mem_erase, mem_range] at hmem
    exact ⟨hmem.1.2, hmem.1.1, fun g hg hgK heq =>
      hmem.2 (mem_image.mpr ⟨g, mem_filter.mpr ⟨hg, hgK⟩, heq⟩)⟩
  -- the colouring
  obtain ⟨col, hcol⟩ : ∃ col : V → ℕ, ∀ v, col v =
      if v = w ∨ v = z then α else if v ∈ F then γ v else c₀ v := ⟨_, fun _ => rfl⟩
  have hcw : col w = α := by
    rw [hcol]
    simp
  have hcz : col z = α := by
    rw [hcol]
    simp
  have hcF : ∀ f ∈ F, col f = γ f := by
    intro f hf
    obtain ⟨-, hfw, hfz⟩ := (hFmem f).mp hf
    rw [hcol]
    simp only [hfw, hfz, or_self, hf, ite_false, ite_true]
  have hcO : ∀ x, x ∉ K → col x = c₀ x := by
    intro x hx
    have hxw : x ≠ w := by
      rintro rfl
      exact hx hw
    have hxz : x ≠ z := by
      rintro rfl
      exact hx hz
    have hxF : x ∉ F := fun h => hx ((hFmem x).mp h).1
    rw [hcol]
    simp only [hxw, hxz, or_self, hxF, ite_false]
  refine ⟨col, fun v => ?_, fun g hg => ?_⟩
  · rw [hcol]
    split_ifs with h1 h2
    · exact hα
    · exact (hγ v h2).1
    · exact hc1 v
  · by_cases hf : ∃ f ∈ g, f ∈ F
    · obtain ⟨f, hfg, hfF⟩ := hf
      obtain ⟨hfK, hfw, hfz⟩ := (hFmem f).mp hfF
      by_cases hx : ∃ x ∈ g, x ∈ K ∧ x ≠ f
      · obtain ⟨x, hxg, hxK, hxf⟩ := hx
        refine ⟨x, hxg, f, hfg, ?_⟩
        rw [hcF f hfF]
        rcases hKcase x hxK with h | h | hxF
        · rw [h, hcw]
          exact (hγ f hfF).2.1.symm
        · rw [h, hcz]
          exact (hγ f hfF).2.1.symm
        · rw [hcF x hxF]
          exact fun h => hxf (hγ2 (mem_coe.mpr hxF) (mem_coe.mpr hfF) h)
      · have hgK : g ∩ K = {f} := by
          ext x
          simp only [mem_inter, mem_singleton]
          constructor
          · rintro ⟨hxg, hxK⟩
            by_contra hxf
            exact hx ⟨x, hxg, hxK, hxf⟩
          · rintro rfl
            exact ⟨hfg, hfK⟩
        obtain ⟨hp1, hp2⟩ := pick_spec (hM.wf g hg) hfg
        have hpK : pick f g ∉ K := fun h => hx ⟨_, hp1, h, hp2⟩
        refine ⟨pick f g, hp1, f, hfg, ?_⟩
        rw [hcO _ hpK, hcF f hfF]
        exact (hγ f hfF).2.2 g hg hgK
    · have hnoF : ∀ x ∈ g, x ∈ K → x = w ∨ x = z := by
        intro x hxg hxK
        rcases hKcase x hxK with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd ⟨x, hxg, h⟩ hf
      by_cases hwzg : w ∈ g ∨ z ∈ g
      · have hgX : g ∈ X := (hXmem g).mpr ⟨hg, hwzg, hnoF⟩
        have htK : t g ∉ K := fun h =>
          (hnoF _ (ht1 g hgX) h).elim (ht2 g hgX) (ht3 g hgX)
        have hne : c₀ (t g) ≠ α := fun h => hαn (mem_image.mpr ⟨g, hgX, h⟩)
        rcases hwzg with h | h
        · refine ⟨t g, ht1 g hgX, w, h, ?_⟩
          rw [hcO _ htK, hcw]
          exact hne
        · refine ⟨t g, ht1 g hgX, z, h, ?_⟩
          rw [hcO _ htK, hcz]
          exact hne
      · have hwg : w ∉ g := fun h => hwzg (Or.inl h)
        have hzg : z ∉ g := fun h => hwzg (Or.inr h)
        obtain ⟨a, ha, b, hb, hab⟩ := hc2 g (mem_del.mpr ⟨hg, hwg⟩)
        have hout : ∀ x ∈ g, x ∉ K := fun x hxg hxK =>
          (hnoF x hxg hxK).elim (fun h : x = w => hwg (h ▸ hxg)) (fun h : x = z => hzg (h ▸ hxg))
        refine ⟨a, ha, b, hb, ?_⟩
        rw [hcO a (hout a ha), hcO b (hout b hb)]
        exact hab

/-! ### The theorem -/

/-- **A-020 §2, many tails.**  If `E` has no ordinary six-clique and the matching theorem holds
for all hypergraphs with fewer vertices, the tails of an all-removable five-clique form at most
one vertex. -/
theorem tails_card_le_one (hM : Hyp E) (hK6 : ¬ HasK6 E) (IH : Ind E) {Q : Finset V}
    (hQc : Q.card = 5) (hQ : Patch E Q) (hQr : ∀ u ∈ Q, Rem E 5 u) :
    (tails E Q).card ≤ 1 := by
  by_contra hcon
  have h2 : 2 ≤ (tails E Q).card := by omega
  have hMJ := b1_mhyp hM hQc hQ hQr h2
  obtain ⟨K, hKc, hK⟩ := IH (b1_J E Q) (b1_verts_lt hM hQc hQ hQr) hMJ
  by_cases h : ∃ u ∈ K, ∃ v ∈ K, u ≠ v ∧ ({u, v} : Finset V) = tails E Q
  · obtain ⟨w, hw, z, hz, hwz, hS⟩ := h
    have hother : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → ({u, v} : Finset V) ≠ {w, z} →
        ({u, v} : Finset V) ∈ E := by
      intro u hu v hv huv hne
      rcases b1_mem_J.mp (hK u hu v hv huv) with h | h
      · exact absurd (h.trans hS.symm) hne
      · exact h.1
    have hnE : ({w, z} : Finset V) ∉ E := by
      intro hE
      refine hK6 ⟨K, hKc, fun u hu v hv huv => ?_⟩
      by_cases hne : ({u, v} : Finset V) = {w, z}
      · rw [hne]
        exact hE
      · exact hother u hu v hv huv hne
    have hwS : w ∈ tails E Q := by
      rw [← hS]
      simp
    have hKrJ := b1_all_rem hMJ hKc hK hw (b1_rem_tail hM hQc hQr hwS)
    have hKr : ∀ x ∈ K, Rem E 5 x := fun x hx => b1_lift hM hQc hQ hQr (hKrJ x hx)
    exact hM.ncol (b1_colour hM hKc hw hz hwz hnE hother hKr)
  · refine hK6 ⟨K, hKc, fun u hu v hv huv => ?_⟩
    rcases b1_mem_J.mp (hK u hu v hv huv) with h' | h'
    · exact absurd ⟨u, hu, v, hv, huv, h'⟩ h
    · exact h'.1

end BK9.Branch

end
