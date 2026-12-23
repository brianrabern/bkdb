import Six.Density

/-! # Keeping path components fixed through successive cycle exchanges -/
open Finset
open BK9.K6Free (colOn_union_add)
namespace BK9.Six
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {J R F A B T U S : Finset V} {x y p t : V}

/-- Keep all components in F intact, allowing the rest of R to change. -/
def Fixed (G : SimpleGraph V) (R F : Finset V) : Prop :=
  F ⊆ R ∧ ∀ i ∈ F, ∀ j ∈ R, G.Adj i j → j ∈ F

def Touch (G : SimpleGraph V) (F : Finset V) (x : V) : Prop :=
  ∃ i ∈ F, G.Adj x i

/-- Only exchange a high in an actual critical subset. The witness S
can change at every step. No move uses a component meeting F. -/
inductive Run (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset V) :
    Finset V → Finset V → Finset V → Finset V → Prop
  | stop {J R : Finset V} : Run G F J R J R
  | step {J R A B S T : Finset V} {x p : V} (s : S ⊆ J) (c : Crit G 3 S) (h : High G S x)
      (a : Active G J R x T) (n : ¬ Touch G F x) (hp : p ∈ T)
      (rest : Run G F (enter J x p) (turn R x p) A B) : Run G F J R A B

theorem Run.relax (r : Run G F J R A B) (u : U ⊆ F) : Run G U J R A B := by
  induction r with
  | stop => exact .stop
  | step s c h a n hp _ ih =>
    exact .step s c h a (fun ⟨i,j,e⟩ => n ⟨i,u j,e⟩) hp ih

/-- A vertex which leaves J along the run has degree six. -/
theorem Run.sat (r : Run G F J R A B) (j : t ∈ J) (out : t ∉ A) : G.degree t = 6 := by
  induction r with
  | stop => exact (out j).elim
  | @step J R A B S T x p s c h a n hp rest ih =>
    by_cases e : t = x
    · subst t
      exact a.ring.sat _ a.ring.root
    exact ih (mem_insert_of_mem (mem_erase.mpr ⟨e,j⟩)) out

/-- To recover a vertex of degree at most two, some new neighbour
must enter J. If F is retained, this neighbour comes from outside F. -/
theorem Run.reentry (r : Run G F J R A B) (o : Opt G J R) (u : Opt G A B)
    (fix' : Fixed G B F) (low : degIn G J t ≤ 2)
    (s : S ⊆ A) (c : Crit G 3 S) (i : t ∈ S) :
    ∃ q ∈ R \ F, G.Adj t q ∧ q ∈ S ∧ G.degree q = 6 := by
  have ge := c.le_degIn i
  obtain ⟨q,j,k⟩ := exists_mem_notMem_of_card_lt_card
    (show (anchors G J t).card < (anchors G S t).card from
      (show degIn G J t < degIn G S t by omega))
  obtain ⟨m,e⟩ := mem_anchors.mp j
  have qa := s m
  have out : q ∉ J := fun l => k (mem_anchors.mpr ⟨l,e⟩)
  have all : q ∈ J ∪ R := o.1.2.1.symm ▸ mem_univ _
  refine ⟨q,mem_sdiff.mpr ⟨(mem_union.mp all).resolve_left out,
    fun z => disjoint_left.mp u.1.1 qa (fix'.1 z)⟩,e,m,?_⟩
  clear all e k j ge i c s low m o u fix'
  induction r with
  | stop => exact (out qa).elim
  | @step J R A B S T x p sub cr h a n hp rest ih =>
    by_cases eq : q = p
    · subst q
      exact a.sat _ hp
    exact ih qa (fun z => out (mem_erase.mp ((mem_insert.mp z).resolve_left eq)).2)

/-- An endpoint of a high edge inside one critical subset. -/
def Key (G : SimpleGraph V) [DecidableRel G.Adj] (J : Finset V) (x : V) : Prop :=
  ∃ S ⊆ J, Crit G 3 S ∧ High G S x ∧ ∃ y, High G S y ∧ G.Adj x y

/-- A root that needs protection in at least one reachable state. -/
def Candidate (G : SimpleGraph V) [DecidableRel G.Adj] (J R F : Finset V) (x : V) : Prop :=
  Touch G F x ∧ ∃ A B, Run G F J R A B ∧ Opt G A B ∧ Fixed G B F ∧ Key G A x

/-- Only protect endpoints of critical high edges. The independence
requirement compares candidates even from two different runs. -/
structure Track (G : SimpleGraph V) [DecidableRel G.Adj] (J R F : Finset V) : Prop where
  opt : Opt G J R
  fixed : Fixed G R F
  keep : ∀ y, Candidate G J R F y → High G J y
  ind : ∀ x, Candidate G J R F x → ∀ y, Candidate G J R F y → ¬ G.Adj x y

structure Terminal (G : SimpleGraph V) [DecidableRel G.Adj] (J R F : Finset V)
    extends Track G J R F where
  largest : ∀ A B D, Track G A B D → D.card ≤ F.card

theorem terminal (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ J R F, Terminal G J R F := by
  classical
  obtain ⟨J,R,o,_⟩ := exists_best G
  have start : Track G J R ∅ :=
    ⟨o,by simp [Fixed],by simp [Candidate,Touch],by simp [Candidate,Touch]⟩
  obtain ⟨F,h,k⟩ := exists_max_image
    (univ.filter fun F : Finset V => ∃ A B, Track G A B F) card
    ⟨∅,mem_filter.mpr ⟨mem_univ _,J,R,start⟩⟩
  obtain ⟨A,B,b⟩ := (mem_filter.mp h).2
  exact ⟨A,B,F,b,fun I K E e => k E (mem_filter.mpr ⟨mem_univ _,I,K,e⟩)⟩

omit [Fintype V] [DecidableRel G.Adj] in
theorem Fixed.restrict (h : Fixed G R F) (u : U ⊆ R) (b : Fixed G B (F ∪ U)) : Fixed G B F := by
  refine ⟨(subset_union_left.trans b.1),?_⟩
  intro i hi j hj e
  have z := b.2 i (mem_union_left _ hi) j hj e
  exact h.2 i hi j ((union_subset h.1 u) z) e

variable (d : ∀ v, G.degree v ≤ 6) (f : G.CliqueFree 3)
include d f

omit f in
theorem Active.away (a : Active G J R x T) (h : Fixed G R F) (n : ¬ Touch G F x) :
    Disjoint T F := by
  obtain ⟨r,i,e⟩ := a.touches d
  refine disjoint_left.mpr fun u hu m => n ⟨r,?_,e⟩
  have w := a.piece.conn u hu r i
  clear i e
  induction w with
  | refl => exact m
  | tail _ b ih => exact h.2 _ ih _ (a.piece.sub b.2) b.1

omit d f in
theorem Track.move (k : Track G J R F)
    (n : ¬ Touch G F x) (hp : p ∈ T) (dis : Disjoint T F) :
    Fixed G (turn R x p) F := by
  refine ⟨fun i hi => mem_erase.mpr ⟨?_,mem_insert_of_mem (k.fixed.1 hi)⟩,?_⟩
  · exact fun e => disjoint_left.mp dis hp (e ▸ hi)
  intro i hi j hj e
  exact k.fixed.2 i hi j ((mem_insert.mp (mem_erase.mp hj).2).resolve_left
    (fun b => n ⟨i,hi,b ▸ e.symm⟩)) e

omit d f [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem Piece.inside (u : Piece G B U) (b : Fixed G B F)
    {i : V} (j : i ∈ U) (hi : i ∈ F) : U ⊆ F := by
  intro v hv
  have w := u.conn i j v hv
  clear hv
  induction w with
  | refl => exact hi
  | tail _ r ih => exact b.2 _ ih _ (u.sub r.2) r.1

omit d f [Fintype V] [DecidableRel G.Adj] in
theorem Piece.extend (u : Piece G R U) (h : Fixed G R F) (b : Fixed G B (F ∪ U)) :
    Piece G B U := by
  refine ⟨subset_union_right.trans b.1,u.conn,?_⟩
  intro i hi j hj e
  exact u.closed i hi j ((union_subset h.1 u.sub) (b.2 i (mem_union_right _ hi) j hj e)) e

/-- After the rotation, the only possible obstacle to enlarging F is a
different high on exactly the same path in some compatible optimum. -/
theorem Track.grow (k : Track G J R F) (a : Active G J R x T)
    (n : ¬ Touch G F x) (hp : p ∈ T)
    (s : S ⊆ J) (c : Crit G 3 S) (h : High G S x)
    (unique : ∀ A B, Run G (F ∪ turn T x p) (enter J x p) (turn R x p) A B →
      Fixed G B (F ∪ turn T x p) →
      ∀ y, Active G A B y (turn T x p) → Key G A y → y = p) :
    Track G (enter J x p) (turn R x p) (F ∪ turn T x p) := by
  let U := turn T x p
  have z := a.rotate d f hp
  have fix' := k.move n hp (a.away d k.fixed n)
  have big : Fixed G (turn R x p) (F ∪ U) := by
    refine ⟨union_subset fix'.1 z.piece.sub,?_⟩
    intro i hi j hj e
    rcases mem_union.mp hi with l|l
    · exact mem_union_left _ (fix'.2 i l j hj e)
    exact mem_union_right _ (z.piece.closed i l j hj e)
  have classify : ∀ y, Candidate G (enter J x p) (turn R x p) (F ∪ U) y →
        y = p ∨ (Candidate G J R F y ∧ ¬ G.Adj y x ∧ ¬ G.Adj y p) := by
    rintro y ⟨t,A,B,run,o,b,key⟩
    obtain ⟨W,w,_,hwy,_⟩ := (show Key G A y from key)
    have hy := (lift_high d o w hwy).1
    obtain ⟨D,u⟩ := activity d f o hy
    obtain ⟨i,j,e⟩ := t
    have m := u.sees (b.1 j) e
    rcases mem_union.mp j with l|l
    · have small := fix'.restrict z.piece.sub b
      have ty : Touch G F y := ⟨i,l,e⟩
      have old : Candidate G J R F y :=
        ⟨ty,A,B,.step s c h a n hp (run.relax subset_union_left),o,small,key⟩
      refine .inr ⟨old,?_,a.across hp f d (k.keep y old) (fun q => n (q ▸ ty))⟩
      intro g
      have xu : x ∈ U := mem_erase.mpr ⟨fun w => a.notT (w ▸ hp),mem_insert_self _ _⟩
      have xd := u.sees (b.1 (mem_union_right _ xu)) g
      exact a.out (k.fixed.1 (u.piece.inside small m l xd))
    have eq : D = U := u.piece.eq (z.piece.extend fix' b) m l
    exact .inl (unique A B run b y (show Active G A B y U from eq ▸ u) key)
  refine ⟨z.opt,big,?_,?_⟩
  · intro y m
    rcases classify y m with rfl|⟨old,r,l⟩
    · exact z.high
    have j := k.keep _ old
    have q := new_degree (t := y) a hp
    simp only [r,l,↓reduceIte,j.2] at q
    exact ⟨mem_insert_of_mem (mem_erase.mpr ⟨fun e => n (e ▸ old.1),j.1⟩),by omega⟩
  intro i hi j hj e
  rcases classify i hi with rfl|⟨u,_,r⟩ <;> rcases classify j hj with rfl|⟨w,_,l⟩
  · exact e.ne rfl
  · exact l e.symm
  · exact r e
  exact k.ind _ u _ w e

/-- The failure of growth gives another actual optimum, not just two
vertices with common neighbours. -/
theorem Terminal.alternate (k : Terminal G J R F) (a : Active G J R x T)
    (n : ¬ Touch G F x) (hp : p ∈ T) (s : S ⊆ J) (c : Crit G 3 S) (h : High G S x) :
    ∃ A B, Run G (F ∪ turn T x p) (enter J x p) (turn R x p) A B ∧
      Fixed G B (F ∪ turn T x p) ∧
      ∃ y, Active G A B y (turn T x p) ∧ Key G A y ∧ y ≠ p := by
  by_contra! no
  have q := k.largest _ _ _ (k.toTrack.grow d f a n hp s c h no)
  have l : F ⊂ F ∪ turn T x p := by
    refine ⟨subset_union_left,fun b => a.out (k.fixed.1 (b (mem_union_right _ ?_)))⟩
    exact mem_erase.mpr ⟨fun w => a.notT (w ▸ hp),mem_insert_self _ _⟩
  exact (card_lt_card l).not_ge q

/-- An outside vertex of degree six with precisely the same neighbours
on the cycle as the specified position. -/
def Twin (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) (p t : V) : Prop :=
  t ∉ C ∧ G.degree t = 6 ∧ ∀ i ∈ C, (G.Adj i t ↔ G.Adj i p)

/-- All positions except possibly the root have twins. -/
def TwinnedCycle (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ C, OddCycleOn G C ∧ 5 ≤ C.card ∧ (∀ i ∈ C, G.degree i = 6) ∧
    ∃ x ∈ C, ∀ p ∈ C, p ≠ x → (∃ t, Twin G C p t) ∧
      (¬ G.Adj x p → ∀ v, G.Adj p v → G.degree v = 6)

theorem Active.other (a : Active G J R p U) (b : Active G A B t U) (ne : t ≠ p) :
    Twin G (insert p U) p t ∧ t ∈ J ∧ degIn G J t ≤ 2 := by
  obtain ⟨r,i,e⟩ := a.touches d
  have g := (b.endpoint_iff i).mpr ((a.endpoint_iff i).mp e.symm)
  have miss := no_common f e.symm g.symm
  have tj : t ∈ J := by
    have l : t ∈ J ∪ R := a.opt.1.2.1.symm ▸ mem_univ _
    exact (mem_union.mp l).resolve_right fun m =>
      b.notT (a.piece.closed _ i _ m g)
  refine ⟨⟨fun h => b.notT ((mem_insert.mp h).resolve_left ne),
    b.ring.sat _ b.ring.root,?_⟩,tj,?_⟩
  · intro z hz
    rcases mem_insert.mp hz with rfl|h
    · exact iff_of_false (fun e => miss e.symm) (fun e => e.ne rfl)
    exact (b.endpoint_iff h).trans (a.endpoint_iff h).symm
  by_contra! ge
  exact no_rival d f a tj ge ne miss (b.ends d)

theorem Terminal.twins (k : Terminal G J R F) (a : Active G J R x T)
    (n : ¬ Touch G F x) (hp : p ∈ T) (s : S ⊆ J) (c : Crit G 3 S) (h : High G S x) :
    ∃ t, Twin G (insert x T) p t ∧ t ∈ J ∧
      degIn G (enter J x p) t ≤ 2 ∧
      degIn G J t ≤ 2 + if G.Adj x p then 1 else 0 := by
  obtain ⟨A,B,_,_,t,b,_,ne⟩ := k.alternate d f a n hp s c h
  obtain ⟨m,j,l⟩ := (a.rotate d f hp).other d f b ne
  unfold turn at m
  rw [insert_erase (mem_insert_of_mem hp)] at m
  have miss : ¬ G.Adj t p := fun e => ((m.2.2 p (mem_insert_of_mem hp)).mp e.symm).ne rfl
  have r := new_degree (t := t) a hp
  have q : G.Adj t x ↔ G.Adj x p := (G.adj_comm _ _).trans (m.2.2 x (mem_insert_self _ _))
  simp only [miss,q,↓reduceIte] at r
  exact ⟨t,m,(mem_erase.mp ((mem_insert.mp j).resolve_left ne)).2,l,by omega⟩

omit d f [Fintype V] [DecidableRel G.Adj] in
theorem distinct_positions {C : Finset V} {k : ℕ} (c : Crit G k C)
    (h : x ∈ C) (j : y ∈ C) (n : x ≠ y)
    (same : ∀ i ∈ C, G.Adj i x ↔ G.Adj i y) : False := by
  obtain ⟨e,l,b⟩ := c.2 x h
  have y' := mem_erase.mpr ⟨n.symm,j⟩
  refine c.1 ⟨fun i => if i = x then e y else e i,?_,?_⟩
  · intro i hi
    dsimp only
    split
    · exact l y y'
    next m => exact l i (mem_erase.mpr ⟨m,hi⟩)
  intro i hi k hk a
  dsimp only
  split_ifs with r s s
  · exact (a.ne (r.trans s.symm)).elim
  · subst i
    exact b y y' k (mem_erase.mpr ⟨s,hk⟩) ((same k hk).mp a.symm).symm
  · subst k
    exact b i (mem_erase.mpr ⟨r,hi⟩) y y' ((same i hi).mp a)
  exact b i (mem_erase.mpr ⟨r,hi⟩) k (mem_erase.mpr ⟨s,hk⟩) a

/-- At internal positions even the neighbours *off* the cycle are
saturated. In the run to the alternative root only two neighbours can
stay on the J side. Both places are taken by twins of adjacent positions. -/
theorem Terminal.internal (k : Terminal G J R F) (a : Active G J R x T)
    (n : ¬ Touch G F x) (hp : p ∈ T) (s : S ⊆ J) (c : Crit G 3 S) (h : High G S x)
    (miss : ¬ G.Adj x p) : ∀ v, G.Adj p v → G.degree v = 6 := by
  obtain ⟨A,B,run,_,t,b,_,ne⟩ := k.alternate d f a n hp s c h
  have z := a.rotate d f hp
  have low := (b.other d f z ne.symm).2.2
  let C := insert x T
  have twoC : ∀ i ∈ C, 1 < (anchors G C i).card := by
    intro i hi
    change 1 < degIn G (insert x T) i
    rw [a.ring.odd.2.2.2 i hi]
    decide
  have one : ∀ i ∈ anchors G C p, ∃ u, Twin G C i u ∧ u ∈ anchors G A p := by
    intro i hi
    obtain ⟨j,e⟩ := mem_anchors.mp hi
    have it := (mem_insert.mp j).resolve_left (show i ≠ x from fun l => miss (l ▸ e.symm))
    obtain ⟨u,m,_⟩ := k.twins d f a n it s c h
    have pu := (m.2.2 p (mem_insert_of_mem hp)).mpr e
    obtain ⟨r,l,q,g,w⟩ := one_lt_card.mp (twoC i j)
    obtain ⟨v,hv,diff⟩ : ∃ v ∈ anchors G C i, v ≠ p := by
      by_cases eq : r = p
      · exact ⟨q,g,eq ▸ w.symm⟩
      exact ⟨r,l,eq⟩
    obtain ⟨vc,iv⟩ := mem_anchors.mp hv
    have vu := (m.2.2 v vc).mpr iv.symm
    have ua : u ∈ A := by
      have l : u ∈ A ∪ B := b.opt.1.2.1.symm ▸ mem_univ _
      exact (mem_union.mp l).resolve_right fun ub => m.1
        (mem_erase.mp (b.piece.closed v (mem_erase.mpr ⟨diff,vc⟩) u ub vu)).2
    exact ⟨u,m,mem_anchors.mpr ⟨ua,pu⟩⟩
  obtain ⟨i,hi,j,hj,ij⟩ := one_lt_card.mp (twoC p (mem_insert_of_mem hp))
  obtain ⟨u,m,ua⟩ := one i hi
  obtain ⟨w,l,wa⟩ := one j hj
  have diff : u ≠ w := by
    rintro rfl
    exact distinct_positions a.ring.crit (mem_anchors.mp hi).1 (mem_anchors.mp hj).1 ij
      (fun r hr => (m.2.2 r hr).symm.trans (l.2.2 r hr))
  have eq : ({u,w} : Finset V) = anchors G A p := eq_of_subset_of_card_le
    (insert_subset ua (singleton_subset_iff.mpr wa)) (by rw [card_pair diff]; exact low)
  intro v e
  by_cases va : v ∈ A
  · have i : v ∈ anchors G A p := mem_anchors.mpr ⟨va,e⟩
    rw [← eq,mem_insert,mem_singleton] at i
    exact i.elim (fun r => r ▸ m.2.1) (fun r => r ▸ l.2.1)
  have all : v ∈ enter J x p ∪ turn R x p := z.opt.1.2.1.symm ▸ mem_univ _
  rcases mem_union.mp all with left|right
  · exact run.sat left va
  exact a.ring.sat _ (mem_erase.mp (z.sees right e)).2

/-- Two lows in the old critical set disappear from *every* critical
set after either endpoint exchange. -/
def Lost (G : SimpleGraph V) [DecidableRel G.Adj] (J S T : Finset V) (x t : V) : Prop :=
  t ∈ lows G S ∧ G.Adj x t ∧ G.degree t = 6 ∧ degIn G J t = 3 ∧
    ∀ p ∈ T, G.Adj x p → ∀ D ⊆ enter J x p, Crit G 3 D → t ∉ D

theorem Terminal.loss (k : Terminal G J R F) (a : Active G J R x T)
    (n : ¬ Touch G F x) (s : S ⊆ J) (c : Crit G 3 S) (h : High G S x) :
    ∃ t u, t ≠ u ∧ Lost G J S T x t ∧ Lost G J S T x u := by
  have one : ∀ p ∈ T, G.Adj x p → ∃ t, Twin G (insert x T) p t ∧ Lost G J S T x t := by
    intro p hp e
    obtain ⟨t,m,j,_,l⟩ := k.twins d f a n hp s c h
    have g := (m.2.2 x a.ring.root).mpr e
    have i : t ∈ anchors G J x := mem_anchors.mpr ⟨j,g⟩
    rw [(lift_high d k.opt s h).2] at i
    have ts := (mem_anchors.mp i).1
    have lo := c.le_degIn ts
    have up := degIn_mono (G := G) s t
    simp only [e,↓reduceIte] at l
    refine ⟨t,m,low_mem.mpr ⟨ts,by omega⟩,g,m.2.1,by omega,?_⟩
    intro q hq b D u r td
    have z := (r.le_degIn td).trans (degIn_mono (G := G) u t)
    have w := new_degree (t := t) a hq
    simp only [g.symm,no_common f b g.symm,↓reduceIte] at w
    omega
  obtain ⟨p,i,q,j,r,e,b⟩ := a.ends d
  obtain ⟨t,m,l⟩ := one p i e
  obtain ⟨u,v,w⟩ := one q j b
  refine ⟨t,u,?_,l,w⟩
  rintro rfl
  exact distinct_positions a.ring.crit (mem_insert_of_mem i) (mem_insert_of_mem j) r
    (fun z hz => (m.2.2 z hz).symm.trans (v.2.2 z hz))

/-- In a single terminal partition this applies to every critical subset,
with no requirement to identify a canonical obstruction across moves. -/
theorem Terminal.critical (k : Terminal G J R F) (s : S ⊆ J) (c : Crit G 3 S)
    (edge : ∃ x ∈ highs G S, ∃ y ∈ highs G S, G.Adj x y) :
    ∃ x T, High G S x ∧ Active G J R x T ∧ ¬ Touch G F x ∧
      (∃ y, High G S y ∧ G.Adj x y) ∧
      (∃ t u, t ≠ u ∧ Lost G J S T x t ∧ Lost G J S T x u) := by
  obtain ⟨x,i,y,j,e⟩ := edge
  have h := mem_highs.mp i
  have l := mem_highs.mp j
  have u := (lift_high d k.opt s h).1
  have v := (lift_high d k.opt s l).1
  by_cases n : Touch G F x
  · have r : ¬ Touch G F y := fun m => k.ind x
      ⟨n,J,R,.stop,k.opt,k.fixed,S,s,c,h,y,l,e⟩ y
      ⟨m,J,R,.stop,k.opt,k.fixed,S,s,c,l,x,h,e.symm⟩ e
    obtain ⟨T,a⟩ := activity d f k.opt v
    exact ⟨y,T,l,a,r,⟨x,h,e.symm⟩,k.loss d f a r s c l⟩
  obtain ⟨T,a⟩ := activity d f k.opt u
  exact ⟨x,T,h,a,n,⟨y,l,e⟩,k.loss d f a n s c h⟩

theorem Terminal.cycle (k : Terminal G J R F) (s : S ⊆ J) (c : Crit G 3 S)
    (edge : ∃ x ∈ highs G S, ∃ y ∈ highs G S, G.Adj x y) : TwinnedCycle G := by
  obtain ⟨x,T,h,a,n,_⟩ := k.critical d f s c edge
  refine ⟨insert x T,a.ring.odd,a.ring.large,a.ring.sat,x,a.ring.root,?_⟩
  intro p hp ne
  obtain ⟨t,m,_⟩ := k.twins d f a n ((mem_insert.mp hp).resolve_left ne) s c h
  exact ⟨⟨t,m⟩,k.internal d f a n ((mem_insert.mp hp).resolve_left ne) s c h⟩

theorem twinned_cycle (density : DensityFour G) (bad : ¬ G.Colorable 5) : TwinnedCycle G := by
  obtain ⟨J,R,F,k⟩ := terminal G
  have no : ¬ ColOn G J 3 := by
    intro col
    apply bad
    rw [← colOn_univ_iff,← k.opt.1.2.1]
    exact colOn_union_add col k.opt.1.2.2
  obtain ⟨S,s,c⟩ := exists_crit J no
  have four := fun v (hv : v ∈ S) => (degIn_mono (G := G) s v).trans (max_four d k.opt (s hv))
  exact k.cycle d f s c (link_lower c four (density f S c)).2

theorem five_of_no_twinned_cycle (density : DensityFour G) (no : ¬ TwinnedCycle G) :
    G.Colorable 5 := by_contra fun bad => no (twinned_cycle d f density bad)

/-- The four vertices in cyclic order, all of degree six. -/
def SixSquare (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ p r t q, p ≠ t ∧ r ≠ q ∧ G.Adj p r ∧ G.Adj r t ∧ G.Adj t q ∧ G.Adj q p ∧
    G.degree p = 6 ∧ G.degree r = 6 ∧ G.degree t = 6 ∧ G.degree q = 6

omit d f [DecidableEq V] in
theorem TwinnedCycle.square (z : TwinnedCycle G) : SixSquare G := by
  obtain ⟨C,o,_,sat,x,hx,l⟩ := z
  obtain ⟨p,hp,e⟩ := degIn_pos_iff.mp (show 0 < degIn G C x by rw [o.2.2.2 x hx]; decide)
  obtain ⟨⟨t,m⟩,_⟩ := l p hp e.ne.symm
  obtain ⟨r,i,q,j,n⟩ := one_lt_card.mp (show 1 < (anchors G C p).card from
    (show 1 < degIn G C p by rw [o.2.2.2 p hp]; decide))
  obtain ⟨u,a⟩ := mem_anchors.mp i
  obtain ⟨v,b⟩ := mem_anchors.mp j
  exact ⟨p,r,t,q,fun k => m.1 (k ▸ hp),n,a,(m.2.2 r u).mpr a.symm,
    ((m.2.2 q v).mpr b.symm).symm,b.symm,sat p hp,sat r u,m.2.1,sat q v⟩

theorem five_of_no_six_square (density : DensityFour G) (no : ¬ SixSquare G) :
    G.Colorable 5 := by_contra fun bad => no (twinned_cycle d f density bad).square

end BK9.Six
