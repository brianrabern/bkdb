import Six.Track

/-! # Constraints shared by the runs for different cycle positions -/
open Finset
open BK9.K6Free (colOn_union_add)
namespace BK9.Six
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {J R A B F S T U C : Finset V} {x y p q t u : V}

/-- A saturated neighbour private to one position that also avoids
all outside vertices with two or more contacts on the cycle. -/
def Clean (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) (p y : V) : Prop :=
  y ∉ C ∧ G.degree y = 6 ∧ G.Adj p y ∧ (∀ i ∈ C, G.Adj y i → i = p) ∧
    ∀ t ∉ C, Ends G C t → ¬ G.Adj y t

variable (d : ∀ v, G.degree v ≤ 6) (f : G.CliqueFree 3)
include d f

theorem Active.clean (a : Active G J R p U) (s : S ⊆ J) (c : Crit G 3 S)
    (h : High G S y) (e : G.Adj p y) : Clean G (insert p U) p y := by
  obtain ⟨j,eq⟩ := lift_high d a.opt s h
  obtain ⟨D,b⟩ := activity d f a.opt j
  have miss : ∀ i ∈ U, ¬ G.Adj y i := fun _ hi => a.across hi f d j e.ne
  refine ⟨fun m => b.out (a.piece.sub ((mem_insert.mp m).resolve_left e.ne.symm)),
    b.ring.sat _ b.ring.root,e,fun i hi g =>
    (mem_insert.mp hi).resolve_right (fun r => miss i r g),?_⟩
  rintro t out ⟨r,i,w,k,n,l,v⟩ g
  have tj : t ∈ J := by
    have all : t ∈ J ∪ R := a.opt.1.2.1.symm ▸ mem_univ _
    exact (mem_union.mp all).resolve_right fun tr =>
      out (a.ring.closed _ i _ (mem_insert_of_mem tr) l.symm)
  have m : t ∈ anchors G J y := mem_anchors.mpr ⟨tj,g⟩
  rw [eq] at m
  have far := no_common f e.symm g.symm
  exact no_rival d f a tj ((c.le_degIn (mem_anchors.mp m).1).trans (degIn_mono s t))
    (fun z => out (mem_insert.mpr (.inl z))) far
    ⟨r,(mem_insert.mp i).resolve_left (fun z => far (z ▸ l)),
      w,(mem_insert.mp k).resolve_left (fun z => far (z ▸ v)),n,l,v⟩

/-- Before the first loss the root is still high. Its first departing
neighbour therefore avoids *all* the twins, regardless of their runs. -/
theorem Run.first (r : Run G U J R A B) (a : Active G J R p U)
    (low : degIn G A p ≤ 2) : ∃ y, Clean G (insert p U) p y := by
  induction r with
  | stop => have := a.high.2; omega
  | @step J R A B S T x q s c h b n pos rest ih =>
    by_cases e : G.Adj p x
    · exact ⟨x,a.clean d f s c h e⟩
    have ne : x ≠ p := by
      obtain ⟨i,j,g⟩ := a.touches d
      exact fun z => n ⟨i,j,z ▸ g⟩
    have z := b.rotate d f pos
    have l := new_degree (t := p) b pos
    simp only [e,b.across pos f d a.high ne,a.high.2,↓reduceIte] at l
    have high : High G (enter J x q) p :=
      ⟨mem_insert_of_mem (mem_erase.mpr ⟨ne.symm,a.high.1⟩),by omega⟩
    have keep := b.stays a.piece (b.private_path d f a ne) pos
    obtain ⟨D,b'⟩ := activity d f z.opt high
    obtain ⟨i,j,g⟩ := a.touches d
    have eq : D = U := b'.piece.eq keep (b'.sees (keep.sub j) g) j
    subst D
    exact ih b' low

/-- As long as U stays put, no high seeing it can be adjacent to
its original root p. Every such high has to see the same endpoints. -/
theorem Active.protect (a : Active G J R p U) (o : Opt G I L)
    (piece : Piece G L U) (touch : Touch G U u) (e : G.Adj p u) : ¬ High G I u := by
  intro high
  obtain ⟨D,b⟩ := activity d f o high
  obtain ⟨i,j,g⟩ := touch
  have eq : D = U := b.piece.eq piece (b.sees (piece.sub j) g) j
  subst D
  obtain ⟨r,k,l⟩ := a.touches d
  have h := (b.endpoint_iff k).mpr ((a.endpoint_iff k).mp l.symm)
  exact no_common f h l e

/-- Once p drops below three, the exclusion propagates to every
neighbour touching the retained path, whether or not it is active. -/
theorem Active.exclude (a : Active G J R p U) (o : Opt G I L)
    (piece : Piece G L U) (pi : p ∈ I) (low : degIn G I p ≤ 2)
    (s : S ⊆ I) (c : Crit G 3 S) :
    p ∉ S ∧ ∀ u, G.Adj p u → Touch G U u → u ∉ S := by
  have ps : p ∉ S := fun m => (Nat.not_le.mpr (show degIn G I p < 3 by omega))
    ((c.le_degIn m).trans (degIn_mono s p))
  refine ⟨ps,?_⟩
  intro u e t i
  have sub : anchors G S u ⊂ anchors G I u := by
    refine ⟨filter_subset_filter _ s,fun l => ps ?_⟩
    exact (mem_anchors.mp (l (mem_anchors.mpr ⟨pi,e.symm⟩))).1
  have lt : degIn G S u < degIn G I u := card_lt_card sub
  exact a.protect d f o piece t e ⟨s i,by have := c.le_degIn i; have := max_four d o (s i); omega⟩

omit d f [Fintype V] [DecidableRel G.Adj] in
theorem Ends.touch (h : Ends G (insert p U) u) : Touch G U u := by
  obtain ⟨r,i,q,j,n,e,g⟩ := h
  rcases mem_insert.mp i with rfl|l
  · exact ⟨q,(mem_insert.mp j).resolve_left n.symm,g⟩
  exact ⟨r,l,e⟩

omit d f in
theorem Active.resident (a : Active G A B t U) (ht : Touch G U u) (n : u ∉ U) :
    u ∈ A := by
  obtain ⟨i,j,e⟩ := ht
  have h : u ∈ A ∪ B := a.opt.1.2.1.symm ▸ mem_univ _
  exact (mem_union.mp h).resolve_right fun l => n (a.piece.closed i j u l e.symm)

omit f in
theorem critical_neighbour (o : Opt G A B) (s : S ⊆ A) (h : High G S t)
    (m : u ∈ A) (e : G.Adj t u) : u ∈ S := by
  have k : u ∈ anchors G A t := mem_anchors.mpr ⟨m,e⟩
  rw [(lift_high d o s h).2] at k
  exact (mem_anchors.mp k).1

/-- A private neighbour of the new root. It misses the whole original
cycle and every other outside vertex with two contacts on it. -/
def Support (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) (t y : V) : Prop :=
  y ∉ C ∧ G.degree y = 6 ∧ G.Adj t y ∧ (∀ i ∈ C, ¬ G.Adj y i) ∧
    ∀ u ∉ C, Ends G C u → G.Adj y u → u = t

/-- The alternate root misses every outside vertex adjacent to the old
root and another position. Its high mate supplies a private neighbour. -/
theorem Active.support (a : Active G J R p U) (b : Active G A B t U)
    (ne : t ≠ p) (key : Key G A t) :
    (∀ u ∉ insert p U, Ends G (insert p U) u → G.Adj p u → ¬ G.Adj t u) ∧
    ∃ y, Support G (insert p U) t y := by
  obtain ⟨D,s,c,h,y,j,e⟩ := key
  obtain ⟨_,pa,low⟩ := b.other d f a ne.symm
  have ps : p ∉ D := fun i => (Nat.not_le.mpr (show degIn G A p < 3 by omega))
    ((c.le_degIn i).trans (degIn_mono s p))
  have away : ∀ u ∉ insert p U, Ends G (insert p U) u → G.Adj p u → u ∉ D := by
    intro u _ m r
    exact (a.exclude d f b.opt b.piece pa low s c).2 _ r m.touch
  have inside : ∀ u ∉ insert p U, Ends G (insert p U) u → u ∈ A :=
    fun _ out m => b.resident m.touch (fun i => out (mem_insert_of_mem i))
  constructor
  · intro u out m r g
    exact away u out m r (critical_neighbour d b.opt s h (inside u out m) g)
  obtain ⟨out,sat,_,single,clean⟩ := b.clean d f s c j e
  have yp : y ≠ p := fun q => ps (q ▸ j.1)
  refine ⟨y,fun l => out (mem_insert_of_mem ((mem_insert.mp l).resolve_left yp)),
    sat,e,?_,?_⟩
  · intro i hi g
    rcases mem_insert.mp hi with rfl|l
    · exact ps (critical_neighbour d b.opt s j pa g)
    exact b.notT ((single i (mem_insert_of_mem l) g) ▸ l)
  intro u n m g
  by_contra diff
  have ud := critical_neighbour d b.opt s j (inside u n m) g
  have pu : ¬ G.Adj p u := fun r => away u n m r ud
  apply clean u (fun z => n (mem_insert_of_mem ((mem_insert.mp z).resolve_left diff))) _ g
  obtain ⟨i,l,r,k,w,ui,ur⟩ := m
  exact ⟨i,mem_insert_of_mem ((mem_insert.mp l).resolve_left (fun z => pu (z ▸ ui.symm))),
    r,mem_insert_of_mem ((mem_insert.mp k).resolve_left (fun z => pu (z ▸ ur.symm))),w,ui,ur⟩

/-- Two contacts, with no assumption on the outside vertex's degree. -/
def CopyAt (G : SimpleGraph V) (C : Finset V) (p t : V) : Prop :=
  t ∉ C ∧ ∀ i ∈ C, (G.Adj i t ↔ G.Adj i p)

/-- The return run at p bounds the number of outside neighbours of p
that also meet another cycle position. -/
def LimitTwo (G : SimpleGraph V) (C : Finset V) (p : V) : Prop :=
  ∃ W : Finset V, W.card ≤ 2 ∧ ∀ u ∉ C, Ends G C u → G.Adj p u → u ∈ W

theorem Active.limit (a : Active G J R p U) (b : Active G A B t U) (ne : t ≠ p) :
    LimitTwo G (insert p U) p := by
  refine ⟨anchors G A p,(b.other d f a ne.symm).2.2,?_⟩
  intro u out e g
  exact mem_anchors.mpr ⟨b.resident e.touch (fun i => out (mem_insert_of_mem i)),g⟩

omit d f [Fintype V] [DecidableEq V] in
theorem CopyAt.ends (m : CopyAt G C p t) (two : degIn G C p = 2) :
    Ends G C t := by
  obtain ⟨i,l,r,k,n⟩ := one_lt_card.mp
    (show 1 < (anchors G C p).card from (show 1 < degIn G C p by omega))
  obtain ⟨j,e⟩ := mem_anchors.mp l
  obtain ⟨w,g⟩ := mem_anchors.mp k
  exact ⟨i,j,r,w,n,((m.2 i j).mpr e.symm).symm,((m.2 r w).mpr g.symm).symm⟩

omit d f [Fintype V] in
theorem positions_eq (c : Crit G 2 C) (o : OddCycleOn G C) (hp : p ∈ C) (hq : q ∈ C)
    (sub : ∀ i ∈ C, G.Adj i p → G.Adj i q) : p = q := by
  have rel : anchors G C p ⊆ anchors G C q := by
    intro i hi
    obtain ⟨j,e⟩ := mem_anchors.mp hi
    exact mem_anchors.mpr ⟨j,(sub i j e.symm).symm⟩
  have eq := eq_of_subset_of_card_le rel (show degIn G C q ≤ degIn G C p by
    rw [o.2.2.2 q hq,o.2.2.2 p hp])
  by_contra ne
  apply distinct_positions c hp hq ne
  intro i hi
  have z : i ∈ anchors G C p ↔ i ∈ anchors G C q := by rw [eq]
  simpa only [mem_anchors,hi,true_and,G.adj_comm p i,G.adj_comm q i] using z

omit d [Fintype V] in
theorem unique_copy (c : Crit G 2 C) (o : OddCycleOn G C) (hx : x ∈ C)
    (all : ∀ i ∈ C, i ≠ x → ∃ z, CopyAt G C i z)
    (lim : ∀ i ∈ C, i ≠ x → LimitTwo G C i)
    (hp : p ∈ C) (ne : p ≠ x) (m : CopyAt G C p t) (out : u ∉ C)
    (covers : ∀ i ∈ C, G.Adj i p → G.Adj i u) : u = t := by
  have two := o.2.2.2
  have pick : ∃ i ∈ C, i ≠ x ∧ G.Adj i p ∧ ¬ G.Adj i x := by
    by_cases adj : G.Adj x p
    · obtain ⟨r,j,q,k,n⟩ := one_lt_card.mp
        (show 1 < (anchors G C p).card from (show 1 < degIn G C p by rw [two p hp]; decide))
      obtain ⟨i,hi,ne'⟩ : ∃ i ∈ anchors G C p, i ≠ x := by
        by_cases eq : r = x
        · exact ⟨q,k,eq ▸ n.symm⟩
        exact ⟨r,j,eq⟩
      obtain ⟨ic,e⟩ := mem_anchors.mp hi
      exact ⟨i,ic,ne',e.symm,no_common f adj.symm e.symm⟩
    by_contra! no
    exact ne (positions_eq c o hp hx (fun i j e => no i j (fun b => adj (b ▸ e)) e))
  obtain ⟨i,hi,ix,e,miss⟩ := pick
  obtain ⟨r,j,q,k,n⟩ := one_lt_card.mp
    (show 1 < (anchors G C i).card from (show 1 < degIn G C i by rw [two i hi]; decide))
  obtain ⟨v,hv,diff⟩ : ∃ v ∈ anchors G C i, v ≠ p := by
    by_cases eq : r = p
    · exact ⟨q,k,eq ▸ n.symm⟩
    exact ⟨r,j,eq⟩
  obtain ⟨vc,g⟩ := mem_anchors.mp hv
  obtain ⟨z,a⟩ := all v vc (fun b => miss (b ▸ g))
  obtain ⟨W,bound,cap⟩ := lim i hi ix
  have tw := cap t m.1 (m.ends (two p hp)) ((m.2 i hi).mpr e)
  have ends : Ends G C u := by
    obtain ⟨r,j,q,k,n⟩ := one_lt_card.mp
      (show 1 < (anchors G C p).card from (show 1 < degIn G C p by rw [two p hp]; decide))
    obtain ⟨r1,r2⟩ := mem_anchors.mp j
    obtain ⟨q1,q2⟩ := mem_anchors.mp k
    exact ⟨r,r1,q,q1,n,(covers r r1 r2.symm).symm,(covers q q1 q2.symm).symm⟩
  have uw := cap u out ends (covers i hi e)
  have zw := cap z a.1 (a.ends (two v vc)) ((a.2 i hi).mpr g)
  have tz : t ≠ z := by
    rintro rfl
    exact distinct_positions c vc hp diff (fun r hr => (a.2 r hr).symm.trans (m.2 r hr))
  have eq : ({t,z} : Finset V) = W := eq_of_subset_of_card_le
    (insert_subset tw (singleton_subset_iff.mpr zw)) (by rw [card_pair tz]; exact bound)
  rw [← eq,mem_insert,mem_singleton] at uw
  refine uw.resolve_right ?_
  rintro rfl
  exact diff.symm (positions_eq c o hp vc (fun r hr e => (a.2 r hr).mp (covers r hr e)))


/-- Static consequences at one non-root position. The last condition
excludes every additional common neighbour of the two cycle neighbours. -/
def JointAt (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) (p : V) : Prop :=
  ∃ t, Twin G C p t ∧ (∃ y, Support G C t y) ∧
    (∀ u ∉ C, Ends G C u → G.Adj p u → ¬ G.Adj t u) ∧
    (∀ u ∉ C, (∀ i ∈ C, G.Adj i p → G.Adj i u) → u = t)

/-- All constraints hold on one cycle, even though each choice of
position can lead to a different final partition. -/
def JointCycle (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ C, Crit G 2 C ∧ OddCycleOn G C ∧ 5 ≤ C.card ∧ (∀ i ∈ C, G.degree i = 6) ∧
    (∀ i ∈ C, ∃ y, Clean G C i y) ∧ ∃ x ∈ C, ∀ p ∈ C, p ≠ x →
      LimitTwo G C p ∧ JointAt G C p ∧
        (¬ G.Adj x p → ∀ v, G.Adj p v → G.degree v = 6)

theorem Terminal.joint (k : Terminal G J R F) (s : S ⊆ J) (c : Crit G 3 S)
    (edge : ∃ x ∈ highs G S, ∃ y ∈ highs G S, G.Adj x y) : JointCycle G := by
  obtain ⟨x,T,h,a,n,⟨y,hy,e⟩,_⟩ := k.critical d f s c edge
  let C := insert x T
  have alt : ∀ p ∈ T, LimitTwo G C p ∧ (∃ v, Clean G C p v) ∧
      ∃ t, Twin G C p t ∧ (∃ w, Support G C t w) ∧
        ∀ u ∉ C, Ends G C u → G.Adj p u → ¬ G.Adj t u := by
    intro p hp
    obtain ⟨A,B,run,_,t,b,key,ne⟩ := k.alternate d f a n hp s c h
    have z := a.rotate d f hp
    obtain ⟨l,j⟩ := z.support d f b ne key
    have clean := (run.relax subset_union_right).first d f z (b.other d f z ne.symm).2.2
    have m := (z.other d f b ne).1
    have bound := z.limit d f b ne
    have eq : insert p (turn T x p) = C := insert_erase (mem_insert_of_mem hp)
    rw [eq] at bound clean m j l
    exact ⟨bound,clean,t,m,j,l⟩
  have all : ∀ p ∈ C, p ≠ x → ∃ t, CopyAt G C p t := by
    intro p hp ne
    obtain ⟨_,_,t,m,_⟩ := alt p ((mem_insert.mp hp).resolve_left ne)
    exact ⟨t,m.1,m.2.2⟩
  have lim : ∀ p ∈ C, p ≠ x → LimitTwo G C p :=
    fun p hp ne => (alt p ((mem_insert.mp hp).resolve_left ne)).1
  refine ⟨C,a.ring.crit,a.ring.odd,a.ring.large,a.ring.sat,?_,x,a.ring.root,?_⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl|m
    · exact ⟨y,a.clean d f s c hy e⟩
    exact (alt i m).2.1
  intro p hp ne
  have i := (mem_insert.mp hp).resolve_left ne
  obtain ⟨bound,_,t,m,j,l⟩ := alt p i
  exact ⟨bound,⟨t,m,j,l,fun _ out cov =>
    unique_copy f a.ring.crit a.ring.odd a.ring.root all lim hp ne ⟨m.1,m.2.2⟩ out cov⟩,
    k.internal d f a n i s c h⟩

theorem joint_cycle (density : DensityFour G) (bad : ¬ G.Colorable 5) : JointCycle G := by
  obtain ⟨J,R,F,k⟩ := terminal G
  have no : ¬ ColOn G J 3 := by
    intro col
    apply bad
    rw [← colOn_univ_iff,← k.opt.1.2.1]
    exact colOn_union_add col k.opt.1.2.2
  obtain ⟨S,s,c⟩ := exists_crit J no
  have four := fun v (hv : v ∈ S) => (degIn_mono (G := G) s v).trans (max_four d k.opt (s hv))
  exact k.joint d f s c (link_lower c four (density f S c)).2

theorem five_of_no_joint_cycle (density : DensityFour G) (no : ¬ JointCycle G) :
    G.Colorable 5 := by_contra fun bad => no (joint_cycle d f density bad)

/-- Two squares x-p-q-t-x and p-q-y-u-p, sharing the edge p-q.
The common-neighbour equations are in the full graph. Together with
triangle-freeness and the two missing edges these give an induced domino. -/
def TightDomino (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ x p q y t u, x ≠ q ∧ p ≠ y ∧ t ≠ p ∧ u ≠ q ∧ t ≠ y ∧ u ≠ x ∧
    G.degree x = 6 ∧ G.degree p = 6 ∧ G.degree q = 6 ∧
    G.degree y = 6 ∧ G.degree t = 6 ∧ G.degree u = 6 ∧
    (∀ v, G.Adj x v ∧ G.Adj q v ↔ v = p ∨ v = t) ∧
    (∀ v, G.Adj p v ∧ G.Adj y v ↔ v = q ∨ v = u) ∧ ¬ G.Adj x y ∧ ¬ G.Adj t u

omit d f [Fintype V] [DecidableEq V] in
theorem next_on_cycle (o : OddCycleOn G C) (hp : p ∈ C) (hx : x ∈ C) (e : G.Adj x p) :
    ∃ q ∈ C, q ≠ x ∧ G.Adj p q ∧ (∀ i ∈ C, G.Adj i p → i = x ∨ i = q) := by
  classical
  obtain ⟨r,j,v,k,n⟩ := one_lt_card.mp
    (show 1 < (anchors G C p).card from (show 1 < degIn G C p by rw [o.2.2.2 p hp]; decide))
  obtain ⟨q,hq,diff⟩ : ∃ q ∈ anchors G C p, q ≠ x := by
    by_cases eq : r = x
    · exact ⟨v,k,eq ▸ n.symm⟩
    exact ⟨r,j,eq⟩
  have xp : x ∈ anchors G C p := mem_anchors.mpr ⟨hx,e.symm⟩
  have eq : ({x,q} : Finset V) = anchors G C p := eq_of_subset_of_card_le
    (insert_subset xp (singleton_subset_iff.mpr hq))
    (by rw [card_pair diff.symm]; exact (o.2.2.2 p hp).le)
  refine ⟨q,(mem_anchors.mp hq).1,diff,(mem_anchors.mp hq).2,?_⟩
  intro i hi g
  have m : i ∈ anchors G C p := mem_anchors.mpr ⟨hi,g.symm⟩
  rwa [← eq,mem_insert,mem_singleton] at m

omit d f in
theorem JointAt.common (m : JointAt G C p) (c : Crit G 2 C) (o : OddCycleOn G C)
    (hp : p ∈ C) (hx : x ∈ C) (hq : q ∈ C) (e : G.Adj x p) (g : G.Adj p q)
    (only : ∀ i ∈ C, G.Adj i p → i = x ∨ i = q) :
    ∃ t, Twin G C p t ∧ (∀ u ∉ C, Ends G C u → G.Adj p u → ¬ G.Adj t u) ∧
      (∀ v, G.Adj x v ∧ G.Adj q v ↔ v = p ∨ v = t) := by
  obtain ⟨t,l,_,b,unique⟩ := m
  refine ⟨t,l,b,fun v => ⟨?_,?_⟩⟩
  · rintro ⟨i,j⟩
    have cov : ∀ z ∈ C, G.Adj z p → G.Adj z v := by
      intro z hz a
      rcases only z hz a with rfl|rfl
      · exact i
      exact j
    by_cases hv : v ∈ C
    · exact .inl (positions_eq c o hp hv cov).symm
    exact .inr (unique v hv cov)
  rintro (rfl|rfl)
  · exact ⟨e,g.symm⟩
  exact ⟨(l.2.2 _ hx).mpr e,(l.2.2 _ hq).mpr g.symm⟩

omit d f in
theorem JointCycle.domino (m : JointCycle G) : TightDomino G := by
  obtain ⟨C,c,o,_,sat,_,x,hx,all⟩ := m
  obtain ⟨p,hp,e⟩ := degIn_pos_iff.mp (show 0 < degIn G C x by rw [o.2.2.2 x hx]; decide)
  obtain ⟨q,hq,qx,g,left⟩ := next_on_cycle o hp hx e
  obtain ⟨y,hy,yp,h,right⟩ := next_on_cycle o hq hp g
  obtain ⟨t,a,miss,first⟩ := (all p hp e.ne.symm).2.1.common c o hp hx hq e g left
  obtain ⟨u,b,_,second⟩ := (all q hq qx).2.1.common c o hq hp hy g h right
  have xy : ¬ G.Adj x y := fun j =>
    ((first y).mp ⟨j,h⟩).elim yp (fun z => a.1 (z ▸ hy))
  have ucopy : CopyAt G C q u := ⟨b.1,b.2.2⟩
  exact ⟨x,p,q,y,t,u,qx.symm,yp.symm,fun z => a.1 (z ▸ hp),fun z => b.1 (z ▸ hq),
    fun z => a.1 (z ▸ hy),fun z => b.1 (z ▸ hx),sat _ hx,sat _ hp,sat _ hq,sat _ hy,
    a.2.1,b.2.1,first,second,xy,miss u b.1 (ucopy.ends (o.2.2.2 q hq)) ((b.2.2 p hp).mpr g)⟩

theorem five_of_no_tight_domino (density : DensityFour G) (no : ¬ TightDomino G) :
    G.Colorable 5 := by_contra fun bad => no ((joint_cycle d f density bad).domino)

end BK9.Six
