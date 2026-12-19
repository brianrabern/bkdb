import Seven.Entrances

/-! The purely graph-theoretic specialisation of the five-colour theorem.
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

/-! The minimum-order reduction, conditional only on the indicated five-colour theorem. -/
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
