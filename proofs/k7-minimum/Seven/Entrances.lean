import Seven.States

/-! Earliest entrances. We charge a reference neighbour if it belongs to
a critical three-colour obstruction at some earliest entrance. -/
open Finset
namespace BK9.Reverse
open K6Free
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D Q R T E L : Finset V} {x y z p : V} {X : Finset (Finset V)}
  {a b c d : Board V} {i j : ℕ}

structure Entry (G : SimpleGraph V) [DecidableRel G.Adj] (a : Board V)
    (p : V) (i : ℕ) (b : Board V) (L : Finset V) : Prop where
  walk : Walk G a i b
  here : p ∈ b.H
  first : ∀ j c, Walk G a j c → p ∈ c.H → i ≤ j
  sub : L ⊆ b.H
  crit : Crit G 3 L

def Charged (G : SimpleGraph V) [DecidableRel G.Adj] (a : Board V) (x : V) : Prop :=
  x ∈ a.H ∧ ¬ Member G a.X x ∧ ∃ p, Member G a.X p ∧ G.Adj x p ∧
    ∃ i b L, Entry G a p i b L ∧ x ∈ L

def Fresh (G : SimpleGraph V) (a : Board V) (x : V) : Prop :=
  x ∈ a.D ∧ ¬ Member G a.X x ∧ Touch G a.X x

def Original (G : SimpleGraph V) (a : Board V) (x : V) : Prop :=
  x ∈ a.D ∧ Member G a.X x

theorem earliest (g : Minimum G) (w : Walk G a j c) (h : p ∈ c.H) :
    ∃ i b L, Entry G a p i b L ∧ i ≤ j := by
  classical
  let P : ℕ → Prop := fun i => ∃ b, Walk G a i b ∧ p ∈ b.H
  have ex : ∃ i, P i := ⟨j,c,w,h⟩
  obtain ⟨b,u,t⟩ := Nat.find_spec ex
  obtain ⟨L,l,m⟩ := exists_crit b.H (u.ready.focus.stable.split.1.not_three g)
  exact ⟨_,b,L,⟨u,t,fun i d r h => Nat.find_min' ex ⟨d,r,h⟩,l,m⟩,Nat.find_min' ex ⟨c,w,h⟩⟩

theorem Entry.last (e : Entry G a p i b L) (h : p ∈ a.D) :
    ∃ j c y, i = j+1 ∧ Walk G a j c ∧ Step G c b y p := by
  cases w : i with
  | zero =>
    have u := w ▸ e.walk
    cases u
    exact False.elim (mem_compl.mp e.here h)
  | succ n =>
    have u : Walk G a (n+1) b := w ▸ e.walk
    cases u with
    | @next n c _ y z v s =>
      have eq : p = z := by
        by_contra no
        have := e.first _ _ v (s.new e.here no)
        omega
      subst z
      exact ⟨_,_,_,rfl,v,s⟩

theorem Entry.rem (e : Entry G a p i b L) (h : p ∈ a.D) : p ∈ removable G b.H 3 := by
  obtain ⟨_,_,_,_,_,s⟩ := e.last h
  exact s.toH

theorem Entry.min_deg (e : Entry G a p i b L) (h : p ∈ a.D) : 3 ≤ degIn G L p := by
  have m := (mem_removable.mp (e.rem h)).2
  apply e.crit.le_degIn
  by_contra n
  exact e.crit.1 (m.mono fun v hv => mem_erase.mpr ⟨by grind,e.sub hv⟩)

theorem Entry.earlier (e : Entry G a p i b L) (h : p ∈ a.D) (hx : x ∈ b.H)
    (ne : x ≠ p) : ∃ j c, j < i ∧ Walk G a j c ∧ x ∈ c.H := by
  obtain ⟨j,c,_,eq,w,s⟩ := e.last h
  exact ⟨j,c,by omega,w,s.new hx ne⟩

theorem Walk.precedes (g : Minimum G) (f : G.CliqueFree 7)
    (w : Walk G a i b) (xo : x ∈ a.D) (hx : x ∈ b.H) (no : ¬ Member G a.X x)
    (pm : Member G a.X p) (adj : G.Adj x p) :
    ∃ j c, j ≤ i ∧ Walk G a j c ∧ p ∈ c.H := by
  induction w with
  | start => exact False.elim (mem_compl.mp hx xo)
  | @next n b c y z u s ih =>
    by_cases ne : x = z
    · subst z
      have v := u.next s
      have m := v.agree.groups
      have r := v.ready.focus.stable.contacts g f s.toH
        (fun t => no (m.member.mpr t)) (m.member.mp pm) adj
      exact ⟨_,c,le_rfl,v,(mem_removable.mp r).1⟩
    obtain ⟨j,d,l,k,t⟩ := ih (s.new hx ne)
    exact ⟨j,d,by omega,k,t⟩

theorem Entry.no_original (e : Entry G a p i b L) (g : Minimum G) (f : G.CliqueFree 7)
    (h : Original G a p) (hx : x ∈ a.D) (n : ¬ Member G a.X x) (adj : G.Adj x p) :
    x ∉ b.H := by
  intro t
  obtain ⟨j,c,l,w,u⟩ := e.earlier h.1 t adj.ne
  obtain ⟨k,d,r,m,v⟩ := w.precedes g f hx u n h.2 adj
  exact (e.first _ _ m v).not_gt (r.trans_lt l)

end BK9.Reverse

/-! Displacement priorities. Only three vertex counts precede the final
triangle comparison. -/
open Finset
namespace BK9.Reverse
open K6Free
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D Q R T E L : Finset V} {x y z p : V} {X : Finset (Finset V)}
  {a b c d : Board V} {i j : ℕ}

noncomputable def count (P : V → Prop) (H : Finset V) : ℕ := by
  classical
  exact (H.filter P).card

omit [Fintype V] in
theorem count_swap (P : V → Prop) (h : y ∈ D) :
    count P D = count P (D.erase y) + (@decide (P y) (Classical.propDecidable _)).toNat := by
  classical
  have a (S : Finset V) (n : y ∉ S) :
      count P (insert y S) = count P S + (decide (P y)).toNat := by
    by_cases p : P y <;> simp [count,filter_insert,p,n]
  have k := a (D.erase y) (notMem_erase _ _)
  rwa [insert_erase h] at k

theorem Step.delta (s : Step G b c y z) (P : V → Prop) :
    count P b.H + (@decide (P z) (Classical.propDecidable _)).toNat =
    count P c.H + (@decide (P y) (Classical.propDecidable _)).toNat := by
  rw [count_swap P (mem_removable.mp s.fromH).1,count_swap P (mem_removable.mp s.toH).1,s.same]
  omega

theorem Step.tie (s : Step G b c y z) {P : V → Prop} (h : P y ↔ P z) :
    count P b.H = count P c.H := by
  have := s.delta P
  by_cases t : P y
  · simp [t,h.mp t] at this; exact this
  simp [t,mt h.mpr t] at this
  omega

theorem Step.up (s : Step G b c y z) {P : V → Prop} (h : ¬ P y) (t : P z) :
    count P b.H < count P c.H := by
  have := s.delta P
  simp [h,t] at this
  omega

theorem Step.down (s : Step G b c y z) {P : V → Prop} (h : P y) (t : ¬ P z) :
    count P c.H < count P b.H := by
  have := s.delta P
  simp [h,t] at this
  omega

structure Displaced (G : SimpleGraph V) [DecidableRel G.Adj] (a b : Board V) : Prop where
  reach : Reaches G a b
  orig : ∀ c, Reaches G a c → count (Original G a) c.H ≤ count (Original G a) b.H

structure Top (G : SimpleGraph V) [DecidableRel G.Adj] (a b : Board V) : Prop
    extends Displaced G a b where
  fresh : ∀ c, Displaced G a c → count (Fresh G a) c.H ≤ count (Fresh G a) b.H
  charge : ∀ c, Displaced G a c → count (Fresh G a) b.H ≤ count (Fresh G a) c.H →
    count (Charged G a) b.H ≤ count (Charged G a) c.H

theorem Ready.top (r : Ready G a) : ∃ b, Top G a b := by
  classical
  let B := univ.filter (Reaches G a)
  have d : a ∈ B := mem_filter.mpr ⟨mem_univ _,0,Walk.start r⟩
  obtain ⟨v,vb,o⟩ := exists_max_image B (fun b => count (Original G a) b.H) ⟨a,d⟩
  have u : Displaced G a v := ⟨(mem_filter.mp vb).2,
    fun c h => o _ (mem_filter.mpr ⟨mem_univ _,h⟩)⟩
  let C := univ.filter (Displaced G a)
  have vc : v ∈ C := mem_filter.mpr ⟨mem_univ _,u⟩
  obtain ⟨w,wc,f⟩ := exists_max_image C (fun b => count (Fresh G a) b.H) ⟨v,vc⟩
  let D := C.filter (fun b => count (Fresh G a) w.H ≤ count (Fresh G a) b.H)
  have wd : w ∈ D := mem_filter.mpr ⟨wc,le_rfl⟩
  obtain ⟨b,bd,i⟩ := exists_min_image D (fun b => count (Charged G a) b.H) ⟨w,wd⟩
  obtain ⟨bc,l⟩ := mem_filter.mp bd
  have high : ∀ c, Displaced G a c → count (Fresh G a) c.H ≤ count (Fresh G a) b.H :=
    fun c h => (f _ (mem_filter.mpr ⟨mem_univ _,h⟩)).trans l
  exact ⟨b,(mem_filter.mp bc).2,high,fun c h e => i _ (mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_univ _,h⟩,l.trans e⟩)⟩

theorem Displaced.keep (t : Displaced G a b) (s : Step G b c y z)
    (h : ¬ Member G b.X y) : Displaced G a c := by
  have l : ¬ Original G a y := fun e => h (t.reach.agree.groups.member.mp e.2)
  have u : ¬ Original G a z := fun e =>
    h (s.kind.mpr ((t.reach.step s).agree.groups.member.mp e.2))
  exact ⟨t.reach.step s,fun d r => (t.orig d r).trans (s.tie (iff_of_false l u)).le⟩

theorem Top.keep (t : Top G a b) (s : Step G b c y z)
    (h : ¬ Member G b.X y) (fy : ¬ Fresh G a y) (cz : ¬ Charged G a z) :
    Top G a c := by
  have d := t.toDisplaced.keep s h
  have no : ¬ Fresh G a z := fun u => (s.up fy u).not_ge (t.fresh _ d)
  have e := s.tie (iff_of_false fy no)
  have n : ¬ Charged G a y := fun u => (s.down u cz).not_ge (t.charge _ d e.le)
  have k := s.tie (iff_of_false n cz)
  exact ⟨d,fun v w => (t.fresh _ w).trans e.le,fun v w l => k.ge.trans (t.charge v w (e.le.trans l))⟩

end BK9.Reverse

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
