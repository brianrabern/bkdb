import Six.Drop

/-! # Comparing the critical subsets from different runs on one cycle -/
open Finset
open BK9.K6Free (colOn_union_add)
namespace BK9.Six
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {J R I L A B C S D F T : Finset V} {x p i t u v w : V}

/-- The two recorded critical subsets are before the drop (S) and
at the final high edge (D). The common initial partition is J,R. -/
structure Trace (G : SimpleGraph V) [DecidableRel G.Adj] (J R C : Finset V) (p : V) where
  I : Finset V
  L : Finset V
  S : Finset V
  A : Finset V
  B : Finset V
  D : Finset V
  t : V
  root : p ∈ C
  first : Run G ∅ J R I L
  last : Run G (C.erase p) I L A B
  piece : Piece G L (C.erase p)
  drop : DropAt G C p I L S
  atStart : ∃ M N, Active G M N p (C.erase p) ∧ Run G (C.erase p) M N I L
  active : Active G A B t (C.erase p)
  twin : Twin G C p t
  sub : D ⊆ A
  crit : Crit G 3 D
  high : High G D t
  mate : ∃ y, High G D y ∧ G.Adj t y

omit [Fintype V] [DecidableRel G.Adj] in
theorem touch_erase (e : Ends G C u) (p : V) : Touch G (C.erase p) u := by
  obtain ⟨r,h,q,k,n,b,g⟩ := e
  by_cases eq : r = p
  · exact ⟨q,mem_erase.mpr ⟨eq ▸ n.symm,k⟩,g⟩
  exact ⟨r,mem_erase.mpr ⟨eq,h⟩,b⟩

theorem Run.stationary (r : Run G F J R A B) (low : G.degree v ≠ 6) :
    v ∈ J ↔ v ∈ A := by
  induction r with
  | stop => rfl
  | @step J R A B S T x p s c h a n hp rest ih =>
    have vx : v ≠ x := fun e => low (e ▸ a.ring.sat x a.ring.root)
    have vp : v ≠ p := fun e => low (e ▸ a.sat p hp)
    rw [← ih,enter,mem_insert,mem_erase]
    simp [vx,vp]

namespace Trace
variable (r : Trace G J R C p)
include r

theorem before : Opt G r.I r.L ∧ r.S ⊆ r.I ∧ Crit G 3 r.S ∧ p ∈ lows G r.S ∧
    ∀ u ∉ C, Ends G C u → G.Adj p u → u ∈ lows G r.S := by
  obtain ⟨_,_,s,c,_,b,_,l,k,_⟩ := r.drop
  exact ⟨b.opt,s,c,l,k⟩

theorem ne : r.t ≠ p := fun e => r.twin.1 (by rw [e]; exact r.root)

theorem ends (o : OddCycleOn G C) : Ends G C r.t :=
  (show CopyAt G C p r.t from ⟨r.twin.1,r.twin.2.2⟩).ends (o.2.2.2 p r.root)

theorem moved (m : v ∈ r.A) (n : v ∉ r.I) : G.degree v = 6 := by
  by_contra low
  exact n ((r.last.stationary low).mpr m)

end Trace

variable (d : ∀ v, G.degree v ≤ 6) (f : G.CliqueFree 3)
include d f

theorem Terminal.trace (k : Terminal G J R F) (a : Active G J R x T)
    (n : ¬ Touch G F x) (hp : p ∈ T) (s : S ⊆ J) (c : Crit G 3 S) (h : High G S x) :
    Nonempty (Trace G J R (insert x T) p) := by
  obtain ⟨A,B,run,_,t,b,⟨D,sub,crit,high,mate⟩,ne⟩ := k.alternate d f a n hp s c h
  have z := a.rotate d f hp
  obtain ⟨I,L,W,pre,post,piece,drop⟩ := (run.relax subset_union_right).locate d f z
    z.piece z.high.1 (by rw [z.high.2]; decide) (b.other d f z ne.symm).2.2
  have m := (z.other d f b ne).1
  rw [turn,insert_erase (mem_insert_of_mem hp)] at m drop
  exact ⟨I,L,W,A,B,D,t,mem_insert_of_mem hp,
    .step s c h a (by simp [Touch]) hp (pre.relax (empty_subset _)),post,piece,drop,
    ⟨_,_,z,pre⟩,b,m,sub,crit,high,mate⟩

namespace Trace
variable (r : Trace G J R C p)
include r

theorem old_low : p ∈ r.A ∧ degIn G r.A p ≤ 2 := by
  obtain ⟨_,_,a,_⟩ := r.atStart
  exact (r.active.other d f a r.ne.symm).2

theorem gone (e : G.Adj p u) (m : Ends G C u) : u ∉ r.D := by
  obtain ⟨_,_,a,_⟩ := r.atStart
  obtain ⟨j,k⟩ := r.old_low d f
  exact (a.exclude d f r.active.opt r.active.piece j k r.sub r.crit).2 u e (touch_erase m p)

omit f in
/-- All four off-cycle neighbours of the replacement belong to its
final critical subset. -/
theorem external (e : G.Adj r.t w) : w ∈ r.D ↔ w ∉ C := by
  constructor
  · intro m j
    have n : w ≠ p := fun eq => ((r.twin.2.2 p r.root).mp (eq ▸ e.symm)).ne rfl
    exact disjoint_left.mp r.active.opt.1.1 (r.sub m) (r.active.piece.sub (mem_erase.mpr ⟨n,j⟩))
  intro out
  have all : w ∈ r.A ∪ r.B := r.active.opt.1.2.1.symm ▸ mem_univ _
  have wa := (mem_union.mp all).resolve_right fun z => out (mem_erase.mp (r.active.sees z e)).2
  exact critical_neighbour d r.active.opt r.sub r.high wa e

/-- A double contact missing the final root cannot occur in the
final critical subset, even if it misses the original position. -/
theorem missing (m : Ends G C u) (ne : u ≠ r.t) (miss : ¬ G.Adj r.t u) :
    u ∉ r.D := by
  by_cases g : G.Adj p u
  · exact r.gone d f g m
  intro h
  obtain ⟨a,i,b,j,n,e,l⟩ := m
  exact no_rival d f r.active (r.sub h) ((r.crit.le_degIn h).trans (degIn_mono r.sub u))
    ne (fun g => miss g.symm) ⟨a,mem_erase.mpr ⟨fun z => g (z ▸ e.symm),i⟩,
      b,mem_erase.mpr ⟨fun z => g (z ▸ l.symm),j⟩,n,e,l⟩

/-- A common external neighbour of the new root and another double
contact has just one neighbour outside D on the A side. -/
theorem shared (out : w ∉ C) (g : G.Adj r.t w)
    (other : u ∉ C) (m : Ends G C u) (ne : u ≠ r.t) (e : G.Adj w u) :
    High G r.A w ∧ w ∈ lows G r.D ∧ G.degree w = 6 ∧
      ∀ z ∈ r.A, G.Adj w z → z ∉ r.D → z = u := by
  have wd := (r.external d g).mpr out
  have ud := r.missing d f m ne (no_common f e g)
  have ua := r.active.resident (touch_erase m p) (fun h => other (mem_erase.mp h).2)
  have low := r.crit.le_degIn wd
  have hi := max_four d r.active.opt (r.sub wd)
  have eq : insert u (anchors G r.D w) = anchors G r.A w := by
    refine eq_of_subset_of_card_le
      (insert_subset (mem_anchors.mpr ⟨ua,e⟩) (filter_subset_filter _ r.sub)) ?_
    rw [card_insert_of_notMem (fun h => ud (mem_anchors.mp h).1)]
    change degIn G r.A w ≤ degIn G r.D w + 1
    omega
  have size := congrArg card eq
  rw [card_insert_of_notMem (fun h => ud (mem_anchors.mp h).1)] at size
  change degIn G r.D w + 1 = degIn G r.A w at size
  have wh : High G r.A w := ⟨r.sub wd,by omega⟩
  obtain ⟨_,a⟩ := activity d f r.active.opt wh
  refine ⟨wh,low_mem.mpr ⟨wd,by omega⟩,a.ring.sat _ a.ring.root,?_⟩
  intro z za wz zd
  have l : z ∈ anchors G r.A w := mem_anchors.mpr ⟨za,wz⟩
  rw [← eq] at l
  exact (mem_insert.mp l).resolve_right (fun h => zd (mem_anchors.mp h).1)

/-- A third double contact cannot use the same external neighbour.
The shared neighbour is also anticomplete to the original cycle. -/
theorem no_third (out : w ∉ C) (g : G.Adj r.t w)
    (other : u ∉ C) (m : Ends G C u) (ne : u ≠ r.t) (e : G.Adj w u) :
    (∀ z ∈ C, ¬ G.Adj w z) ∧
    ∀ z ∉ C, Ends G C z → G.Adj w z → z = r.t ∨ z = u := by
  obtain ⟨h,_,_,only⟩ := r.shared d f out g other m ne e
  constructor
  · intro z hz b
    by_cases n : z = p
    · subst z
      obtain ⟨j,l⟩ := r.old_low d f
      have pd : p ∉ r.D := fun h' =>
        (Nat.not_le.mpr (show degIn G r.A p < 3 by omega))
          ((r.crit.le_degIn h').trans (degIn_mono r.sub p))
      exact other ((only p j b pd) ▸ r.root)
    exact r.active.across (mem_erase.mpr ⟨n,hz⟩) f d h g.ne b
  intro z zo zm wz
  by_cases n : z = r.t
  · exact .inl n
  have za := r.active.resident (touch_erase zm p) (fun h => zo (mem_erase.mp h).2)
  exact .inr (only z za wz (r.missing d f zm n (no_common f wz g)))

/-- For adjacent positions compare the four final neighbours of the
second twin to the pre-drop obstruction of the first run. -/
theorem split (b : Trace G J R C i) (o : OddCycleOn G C) (e : G.Adj p i) :
    let N := anchors G b.D b.t
    N.card = 4 ∧ b.t ∈ lows G r.S ∧
    anchors G r.S b.t = insert p (N ∩ r.S) ∧
    (N ∩ r.S).card = 2 ∧ (N \ r.S).card = 2 ∧
    ∀ w ∈ N \ r.S, w ∈ r.L ∧ G.degree w = 6 ∧ ∀ z ∈ C, ¬ G.Adj w z := by
  intro N
  obtain ⟨opt,s,_,lp,k⟩ := r.before
  have g := (b.twin.2.2 p r.root).mpr e
  have m := b.ends o
  have low := k _ b.twin.1 m g
  obtain ⟨ts,td⟩ := low_mem.mp low
  have same : anchors G r.S b.t = anchors G r.I b.t := by
    refine eq_of_subset_of_card_le (filter_subset_filter _ s) ?_
    change degIn G r.I b.t ≤ degIn G r.S b.t
    obtain ⟨_,_,a,_⟩ := r.atStart
    have ne : degIn G r.I b.t ≠ 4 := fun h =>
      a.protect d f opt r.piece (touch_erase m p) g ⟨s ts,h⟩
    have := max_four d opt (s ts)
    omega
  have eq : anchors G r.S b.t = insert p (N ∩ r.S) := by
    ext w
    rw [mem_anchors,mem_insert,mem_inter]
    constructor
    · rintro ⟨ws,l⟩
      by_cases n : w = p
      · exact .inl n
      have out : w ∉ C := fun wc => disjoint_left.mp opt.1.1 (s ws)
        (r.piece.sub (mem_erase.mpr ⟨n,wc⟩))
      exact .inr ⟨mem_anchors.mpr ⟨(b.external d l).mpr out,l⟩,ws⟩
    rintro (rfl|⟨q,ws⟩)
    · exact ⟨(low_mem.mp lp).1,g.symm⟩
    exact ⟨ws,(mem_anchors.mp q).2⟩
  have pn : p ∉ N := fun i => (b.external d g.symm).mp (mem_anchors.mp i).1 r.root
  have size : N.card = 4 := b.high.2
  have a : (anchors G r.S b.t).card = 3 := td
  rw [eq,card_insert_of_notMem (fun h => pn (mem_inter.mp h).1)] at a
  have l := card_sdiff_add_card_inter N r.S
  refine ⟨size,low,eq,by omega,by omega,?_⟩
  intro w hw
  obtain ⟨wn,ws⟩ := mem_sdiff.mp hw
  obtain ⟨wd,tw⟩ := mem_anchors.mp wn
  have wi : w ∉ r.I := by
    intro j
    have h : w ∈ anchors G r.I b.t := mem_anchors.mpr ⟨j,tw⟩
    rw [← same] at h
    exact ws (mem_anchors.mp h).1
  have wl : w ∈ r.L := (mem_union.mp (show w ∈ r.I ∪ r.L by rw [opt.1.2.1]; simp)).resolve_left wi
  have sat : G.degree w = 6 := by
    by_contra z
    exact wi ((r.first.stationary z).mp ((b.first.stationary z).mpr
      ((b.last.stationary z).mpr (b.sub wd))))
  refine ⟨wl,sat,?_⟩
  intro z hz wz
  by_cases n : z = p
  · subst z
    exact no_common f g.symm tw.symm wz
  exact (b.external d tw).mp wd (mem_erase.mp
    (r.piece.closed z (mem_erase.mpr ⟨n,hz⟩) w wl wz.symm)).2

omit d f in
theorem different {j : V} (b : Trace G J R C i) (a : Trace G J R C j)
    (o : OddCycleOn G C) (c : Crit G 2 C) (e : G.Adj p i) (g : G.Adj p j) (n : i ≠ j) :
    anchors G r.S b.t ≠ anchors G r.S a.t := by
  have ne : b.t ≠ a.t := by
    intro eq
    apply distinct_positions c b.root a.root n
    intro w hw
    have l := b.twin.2.2 w hw
    rw [eq] at l
    exact l.symm.trans (a.twin.2.2 w hw)
  obtain ⟨_,_,cr,_,k⟩ := r.before
  have bs := (low_mem.mp (k _ b.twin.1 (b.ends o) ((b.twin.2.2 _ r.root).mpr e))).1
  have as' := (low_mem.mp (k _ a.twin.1 (a.ends o) ((a.twin.2.2 _ r.root).mpr g))).1
  intro eq
  apply distinct_positions cr bs as' ne
  intro w hw
  have l : w ∈ anchors G r.S b.t ↔ w ∈ anchors G r.S a.t := by rw [eq]
  simpa only [mem_anchors,hw,true_and,G.adj_comm b.t w,G.adj_comm a.t w] using l

end Trace
omit d f [Fintype V] in
/-- If a vertex sees two of the three neighbours of a critical low,
it must have the colour of the third whenever the low is deleted. -/
theorem forced_colour (c : Crit G 3 S) (lp : p ∈ lows G S)
    (u₁ : u ∈ S) (v₁ : v ∈ S) (x₁ : x ∈ S) (w₁ : w ∈ S) (pw : p ≠ w)
    (pu : G.Adj p u) (pv : G.Adj p v) (px : G.Adj p x)
    (uv : u ≠ v) (ux : u ≠ x) (vx : v ≠ x) (wu : G.Adj w u) (wv : G.Adj w v)
    (k : V → ℕ) (bound : ∀ z ∈ S.erase p, k z < 3)
    (proper : ∀ z ∈ S.erase p, ∀ y ∈ S.erase p, G.Adj z y → k z ≠ k y) :
    k w = k x := by
  have eq : ({u,v,x} : Finset V) = anchors G S p := by
    refine eq_of_subset_of_card_le (insert_subset (mem_anchors.mpr ⟨u₁,pu⟩)
      (insert_subset (mem_anchors.mpr ⟨v₁,pv⟩) (singleton_subset_iff.mpr
        (mem_anchors.mpr ⟨x₁,px⟩)))) ?_
    rw [card_insert_of_notMem (by simp [uv,ux]),card_pair vx]
    exact (low_mem.mp lp).2.le
  have ww := mem_erase.mpr ⟨pw.symm,w₁⟩
  by_contra diff
  have miss : ∀ z ∈ S, G.Adj p z → k w ≠ k z := by
    intro z hz g
    have l : z ∈ anchors G S p := mem_anchors.mpr ⟨hz,g⟩
    rw [← eq,mem_insert,mem_insert,mem_singleton] at l
    rcases l with rfl|rfl|rfl
    · exact proper w ww _ (mem_erase.mpr ⟨g.ne.symm,hz⟩) wu
    · exact proper w ww _ (mem_erase.mpr ⟨g.ne.symm,hz⟩) wv
    exact diff
  refine c.1 ⟨fun z => if z = p then k w else k z,?_,?_⟩
  · intro z hz
    dsimp only
    split
    · exact bound _ ww
    next h => exact bound _ (mem_erase.mpr ⟨h,hz⟩)
  intro z hz y hy e
  dsimp only
  split_ifs with i j j
  · exact (e.ne (i.trans j.symm)).elim
  · subst z; exact miss y hy e
  · subst y; exact (miss z hz e.symm).symm
  exact proper z (mem_erase.mpr ⟨i,hz⟩) y (mem_erase.mpr ⟨j,hy⟩) e

omit d [Fintype V] in
/-- A square of lows can be list-coloured by orienting it cyclically. -/
theorem no_low_square (c : Crit G 3 S)
    (hp : p ∈ lows G S) (hu : u ∈ lows G S) (hw : w ∈ lows G S) (hv : v ∈ lows G S)
    (pw : p ≠ w) (uv : u ≠ v) (a : G.Adj p u) (b : G.Adj u w)
    (e : G.Adj w v) (g : G.Adj v p) : False := by
  classical
  let X : Finset V := {p,w}
  let Y : Finset V := {u,v}
  let W := X ∪ Y
  let R := fun i j => G.Adj i j ∧ ¬ ((i = p ∧ j = u) ∨ (i = u ∧ j = w) ∨
    (i = w ∧ j = v) ∨ (i = v ∧ j = p))
  have a' := a.ne
  have b' := b.ne
  have e' := e.ne
  have g' := g.ne
  have np := no_common f b a
  have nu := no_common f e b
  have np' : ¬ G.Adj w p := fun r => np r.symm
  have nu' : ¬ G.Adj v u := fun r => nu r.symm
  have orien : KernelOrientation G X Y R := by
    refine ⟨?_,fun _ _ h => h.1,?_,?_⟩
    · simp [X,np,np']
    · intro i j l
      unfold R
      have := l.symm
      grind
    · simp [Y,nu,nu']
  have sub : W ⊆ lows G S :=
    union_subset (insert_subset hp (singleton_subset_iff.mpr hw))
      (insert_subset hu (singleton_subset_iff.mpr hv))
  have inside := sub.trans (show lows G S ⊆ S from filter_subset _ _)
  have each : ∀ z ∈ W, ∃ j ∈ W, G.Adj z j ∧ ¬ R z j := by
    intro z hz
    simp only [W,X,Y,mem_union,mem_insert,mem_singleton] at hz
    rcases hz with (rfl|rfl)|(rfl|rfl)
    · exact ⟨u,by simp [W,Y],a,by simp [R]⟩
    · exact ⟨v,by simp [W,Y],e,by simp [R]⟩
    · exact ⟨w,by simp [W,X],b,by simp [R]⟩
    exact ⟨p,by simp [W,X],g,by simp [R]⟩
  apply c.no_choosable inside ⟨p,by simp [W,X]⟩
  intro L large
  apply orien.list_col (show W ⊆ X ∪ Y from Subset.refl _)
  intro z hz
  obtain ⟨j,hj,l⟩ := each z hz
  have k := CrossingExcess.lost orien.adjacent
    (singleton_subset_iff.mpr hj) (v := z) (by simpa using l)
  rw [card_singleton] at k
  have total : degIn G S z = degIn G W z + degIn G (S \ W) z := by
    rw [← degIn_union disjoint_sdiff,union_sdiff_of_subset inside]
  have := (low_mem.mp (sub hz)).2
  have := large z hz
  omega

namespace Trace
variable {j : V} (r : Trace G J R C p) (b : Trace G J R C i) (a : Trace G J R C j)
include b a

omit d f in
theorem distinct (c : Crit G 2 C) (n : i ≠ j) : b.t ≠ a.t := by
  intro eq
  apply distinct_positions c b.root a.root n
  intro w hw
  have l := b.twin.2.2 w hw
  rw [eq] at l
  exact l.symm.trans (a.twin.2.2 w hw)

include r in
/-- A shared external neighbour cannot be a low in the pre-drop
obstruction. It is absent from the centre's final obstruction, and low
in both adjacent positions' final obstructions. -/
theorem four_roles (o : OddCycleOn G C) (c : Crit G 2 C)
    (e : G.Adj p i) (g : G.Adj p j) (n : i ≠ j)
    (out : w ∉ C) (bw : G.Adj b.t w) (aw : G.Adj a.t w) :
    (w ∈ r.I → High G r.S w) ∧ w ∉ r.D ∧
    w ∈ lows G b.D ∧ w ∈ lows G a.D ∧ G.degree w = 6 := by
  have ne := b.distinct a c n
  have pb := (b.twin.2.2 p r.root).mpr e
  have pa := (a.twin.2.2 p r.root).mpr g
  obtain ⟨_,bl,sat,_⟩ := b.shared d f out bw a.twin.1 (a.ends o) ne.symm aw.symm
  obtain ⟨_,al,_⟩ := a.shared d f out aw b.twin.1 (b.ends o) ne bw.symm
  refine ⟨?_,?_,bl,al,sat⟩
  · intro wi
    obtain ⟨opt,sub,crit,lp,k⟩ := r.before
    have lb := k _ b.twin.1 (b.ends o) pb
    have la := k _ a.twin.1 (a.ends o) pa
    obtain ⟨bs,bd⟩ := low_mem.mp lb
    obtain ⟨_,_,z,_⟩ := r.atStart
    have nh := z.protect d f opt r.piece (touch_erase (b.ends o) p) pb
    have eq : anchors G r.S b.t = anchors G r.I b.t := by
      refine eq_of_subset_of_card_le (filter_subset_filter _ sub) ?_
      change degIn G r.I b.t ≤ degIn G r.S b.t
      have := max_four d opt (sub bs)
      have bad : degIn G r.I b.t ≠ 4 := fun h => nh ⟨sub bs,h⟩
      omega
    have l : w ∈ anchors G r.I b.t := mem_anchors.mpr ⟨wi,bw⟩
    rw [← eq] at l
    have ws := (mem_anchors.mp l).1
    have notlow : degIn G r.S w ≠ 3 := fun h =>
      no_low_square f crit lp lb (low_mem.mpr ⟨ws,h⟩) la (fun z => out (z ▸ r.root))
        ne pb bw aw.symm pa.symm
    have := crit.le_degIn ws
    have := (degIn_mono (G := G) sub w).trans (max_four d opt wi)
    exact ⟨ws,by omega⟩
  intro wd
  have bn := r.gone d f pb (b.ends o)
  have an := r.gone d f pa (a.ends o)
  have ba := r.active.resident (touch_erase (b.ends o) p) (fun h => b.twin.1 (mem_erase.mp h).2)
  have aa := r.active.resident (touch_erase (a.ends o) p) (fun h => a.twin.1 (mem_erase.mp h).2)
  have incl : insert b.t (insert a.t (anchors G r.D w)) ⊆ anchors G r.A w :=
    insert_subset (mem_anchors.mpr ⟨ba,bw.symm⟩)
      (insert_subset (mem_anchors.mpr ⟨aa,aw.symm⟩) (filter_subset_filter _ r.sub))
  have l := card_le_card incl
  rw [card_insert_of_notMem (fun h => bn (mem_anchors.mp ((mem_insert.mp h).resolve_left ne)).1),
    card_insert_of_notMem (fun h => an (mem_anchors.mp h).1)] at l
  change degIn G r.D w + 1 + 1 ≤ degIn G r.A w at l
  have := r.crit.le_degIn wd
  have := max_four d r.active.opt (r.sub wd)
  omega

end Trace
/-- The whole family has one common starting partition. -/
structure Family (G : SimpleGraph V) [DecidableRel G.Adj] (J R C : Finset V) (x : V) where
  crit : Crit G 2 C
  odd : OddCycleOn G C
  size : 5 ≤ C.card
  sat : ∀ z ∈ C, G.degree z = 6
  root : x ∈ C
  clean : ∃ y, Clean G C x y
  internal : ∀ i ∈ C, i ≠ x → ¬ G.Adj x i → ∀ v, G.Adj i v → G.degree v = 6
  data : ∀ i ∈ C, i ≠ x → Trace G J R C i

theorem Terminal.family (k : Terminal G J R F) (s : S ⊆ J) (c : Crit G 3 S)
    (edge : ∃ x ∈ highs G S, ∃ y ∈ highs G S, G.Adj x y) :
    ∃ C x, Nonempty (Family G J R C x) := by
  obtain ⟨x,T,h,a,n,⟨y,hy,e⟩,_⟩ := k.critical d f s c edge
  exact ⟨insert x T,x,⟨a.ring.crit,a.ring.odd,a.ring.large,a.ring.sat,a.ring.root,
    ⟨y,a.clean d f s c hy e⟩,
    fun _ m l => k.internal d f a n ((mem_insert.mp m).resolve_left l) s c h,
    fun _ m l => Classical.choice (k.trace d f a n ((mem_insert.mp m).resolve_left l) s c h)⟩⟩

theorem trace_family (density : DensityFour G) (bad : ¬ G.Colorable 5) :
    ∃ J R C x, Nonempty (Family G J R C x) := by
  obtain ⟨J,R,F,k⟩ := terminal G
  have no : ¬ ColOn G J 3 := by
    intro col
    apply bad
    rw [← colOn_univ_iff,← k.opt.1.2.1]
    exact colOn_union_add col k.opt.1.2.2
  obtain ⟨S,s,c⟩ := exists_crit J no
  have four := fun v (hv : v ∈ S) => (degIn_mono (G := G) s v).trans (max_four d k.opt (s hv))
  exact ⟨J,R,k.family d f s c (link_lower c four (density f S c)).2⟩

namespace Family
variable (k : Family G J R C x)
include k

theorem unique (hi : i ∈ C) (n : i ≠ x) (out : u ∉ C)
    (cov : ∀ z ∈ C, G.Adj z i → G.Adj z u) : u = (k.data i hi n).t := by
  have all : ∀ j ∈ C, j ≠ x → ∃ z, CopyAt G C j z := by
    intro j hj ne
    have m := (k.data j hj ne).twin
    exact ⟨_,m.1,m.2.2⟩
  have lim : ∀ j ∈ C, j ≠ x → LimitTwo G C j := by
    intro j hj ne
    let a := k.data j hj ne
    obtain ⟨_,_,b,_⟩ := a.atStart
    have l := b.limit d f a.active a.ne
    rwa [insert_erase hj] at l
  have m := (k.data i hi n).twin
  exact unique_copy f k.crit k.odd k.root all lim hi n ⟨m.1,m.2.2⟩ out cov

/-- One of the two missing neighbours can always be chosen distinct
from the high mate, which is already private to this twin. -/
theorem two (hi : i ∈ C) (n : i ≠ x) :
    let t := (k.data i hi n).t
    ∃ y z, y ≠ z ∧ Support G C t y ∧ G.Adj t z ∧ z ∉ C ∧
      G.degree z = 6 ∧ ∀ q ∈ C, ¬ G.Adj z q := by
  let a := k.data i hi n
  have two := k.odd.2.2.2
  obtain ⟨p,hp,q,hq,diff⟩ := one_lt_card.mp
    (show 1 < (anchors G C i).card from (show 1 < degIn G C i by rw [two i hi]; decide))
  obtain ⟨r,hr,rx⟩ : ∃ r ∈ anchors G C i, r ≠ x := by
    by_cases eq : p = x
    · exact ⟨q,hq,eq ▸ diff.symm⟩
    exact ⟨p,hp,eq⟩
  obtain ⟨rc,ri⟩ := mem_anchors.mp hr
  let b := k.data r rc rx
  obtain ⟨_,_,_,_,l,m⟩ := b.split d f a k.odd ri.symm
  obtain ⟨M,N,j,_⟩ := a.atStart
  have key : Key G a.A a.t := ⟨a.D,a.sub,a.crit,a.high,a.mate⟩
  obtain ⟨y,support⟩ := (j.support d f a.active a.ne key).2
  rw [insert_erase hi] at support
  obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp (show 1 < (anchors G a.D a.t \ b.S).card by omega)
  obtain ⟨z,hz,yn⟩ : ∃ z ∈ anchors G a.D a.t \ b.S, y ≠ z := by
    by_cases eq : y = u
    · exact ⟨v,hv,eq ▸ ne⟩
    exact ⟨u,hu,eq⟩
  obtain ⟨zd,g⟩ := mem_anchors.mp (mem_sdiff.mp hz).1
  exact ⟨y,z,yn,support,g,(a.external d g).mp zd,(m z hz).2⟩

/-- A twin cannot see two other twins. In fact the second contact
need only be an outside vertex meeting the cycle twice. -/
theorem matching (hi : i ∈ C) (n : i ≠ x) (hp : p ∈ C) (q : p ≠ x)
    (e : G.Adj (k.data i hi n).t (k.data p hp q).t)
    (out : u ∉ C) (m : Ends G C u) (g : G.Adj (k.data i hi n).t u) :
    u = (k.data p hp q).t := by
  by_contra ne
  let a := k.data i hi n
  let b := k.data p hp q
  have h := b.no_third d f a.twin.1 e.symm out m ne g
  obtain ⟨z,hz,_,_,_,l,_⟩ := a.ends k.odd
  exact h.1 z hz l

end Family
end BK9.Six
