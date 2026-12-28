import AgreementPeel

/-! A forced agreement at an exposed high gives an actual Ore separation. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph LowTriangle
variable {V : Type*} [DecidableEq V] {G H : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel H.Adj] {S R X D T : Finset V} {x y v : V}

theorem cold (crit : CriticalOn G S) (f : Frame G S)
    (hx : HighAt G S x) (hy : HighAt G S y) (ne : x ≠ y) (miss : ¬ G.Adj x y)
    (m : v ∈ S) (l : G.Adj x v) (r : G.Adj y v) : v ∈ lowPart G 4 S := by
  apply mem_filter.mpr
  refine ⟨m,?_⟩
  have k : degIn G S v ≠ 5 := fun d => miss (f.cluster hx hy ⟨m,d⟩ ne l r)
  have := f.cap v m
  have := crit.min_degree m
  omega

theorem expose (crit : CriticalOn G S) (f : Frame G S)
    (hx : HighAt G S x) (hy : HighAt G S y) (ne : x ≠ y)
    (sub : T ⊆ S) (sz : T.card = 3) (cl : CliqueOn G T)
    (l : ∀ i ∈ T, G.Adj x i) (r : ∀ i ∈ T, G.Adj y i) : HasTerminal G S := by
  have miss : ¬ G.Adj x y := by
    intro e
    have a : x ∉ insert y T := by
      simp [ne,show x ∉ T from fun m => (l x m).ne rfl]
    have b : y ∉ T := fun m => (r y m).ne rfl
    exact crit.no_high_five (insert_subset hx.1 (insert_subset hy.1 sub))
      (by rw [card_insert_of_notMem a,card_insert_of_notMem b,sz])
      (extend_clique (extend_clique cl r) (fun i m => (mem_insert.mp m).elim
        (fun eq => eq.symm ▸ e) (l i))) (mem_insert_self ..) hx.2.ge
  exact ⟨T,x,y,⟨sz,fun i m => cold crit f hx hy ne miss (sub m) (l i m) (r i m),
    cl,hx.1,hy.1,ne,miss,l,r⟩,hx.2,hy.2⟩

namespace Patch
variable (p : Patch G H S R X x y) (crit : CriticalOn G S) (ch : CriticalOn H X)
  (no : ¬ HasTerminal G S)
include p
omit [DecidableEq V] [DecidableRel H.Adj] in
theorem away {a b} (ha : a ∈ X) (hb : b ∈ X) (a' : a ≠ x) (b' : b ≠ x)
    (e : H.Adj a b) : G.Adj a b := (p.back ha hb e).resolve_right (by tauto)

include crit no in
theorem cut (ore : FiveOreOn H X) :
    ∃ T v, LowTriangle H X T y v ∧ x ∈ T ∧ HighAt H X y ∧ HighAt H X v := by
  rcases ore.has_terminal p.valid.cap p.valid.covered with ⟨sz,cl⟩ | ⟨T,u,w,d,a,b⟩
  · have ne := p.ne
    let L := (X.erase x).erase y
    have lm {i} (m : i ∈ L) : i ∈ X ∧ i ≠ x ∧ i ≠ y :=
      ⟨(mem_erase.mp (mem_erase.mp m).2).2,(mem_erase.mp (mem_erase.mp m).2).1,(mem_erase.mp m).1⟩
    have edge {i j} (m : i ∈ L) (n : j ∈ X) (e : i ≠ j) : G.Adj i j :=
      (p.back (lm m).1 n (cl _ (lm m).1 _ n e)).resolve_right
        (by have := lm m; tauto)
    exact (no (expose crit p.frame p.hx p.hy ne (T := L) (fun _ m => p.xs (lm m).1)
      (by unfold L; rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,p.ym⟩),
        card_erase_of_mem p.xm,sz]) (fun _ m _ n e => edge m (lm n).1 e)
      (fun _ m => (edge m p.xm (lm m).2.1).symm)
      (fun _ m => (edge m p.ym (lm m).2.2).symm))).elim
  have hu : HighAt H X u := ⟨d.hx,a⟩
  have hw : HighAt H X w := ⟨d.hy,b⟩
  have tm {i} (m : i ∈ T) : i ∈ X := (mem_filter.mp (d.low m)).1
  have xt : x ∈ T := by
    by_contra out
    have nx {i} (m : i ∈ T) : i ≠ x := fun e => out (e ▸ m)
    exact no (expose crit p.frame (p.high hu) (p.high hw) d.ne
      (fun _ m => p.xs (tm m)) d.size
      (fun _ m _ n e => p.away (tm m) (tm n) (nx m) (nx n) (d.clique _ m _ n e))
      (fun _ m => p.away d.hx (tm m) (p.notx hu) (nx m) (d.first _ m))
      (fun _ m => p.away d.hy (tm m) (p.notx hw) (nx m) (d.second _ m)))
  by_cases i : u = y
  · subst u; exact ⟨T,w,d,xt,hu,hw⟩
  by_cases j : w = y
  · subst w; exact ⟨T,u,d.swap,xt,hw,hu⟩
  have left := (p.back d.hx p.xm (d.first _ xt)).resolve_right
    (by have := p.notx hu; tauto)
  have right := (p.back d.hy p.xm (d.second _ xt)).resolve_right
    (by have := p.notx hw; tauto)
  exact (d.missing ((p.same hu hw).mpr
    (p.frame.cluster (p.high hu) (p.high hw) p.hx d.ne left right))).elim


variable (d : LowTriangle H X T y v) (xt : x ∈ T) (hy : HighAt H X y) (hv : HighAt H X v)
include d xt
omit [DecidableEq V] in
theorem real {i} (m : i ∈ T) (n : i ≠ x) : G.Adj x i := by
  have ny : i ≠ y := fun e => d.x_out (e ▸ m)
  exact (p.back p.xm (mem_filter.mp (d.low m)).1 (d.clique _ xt _ m n.symm)).resolve_right
    (by have := p.ne; tauto)

omit [DecidableEq V] in
theorem vx : G.Adj v x :=
  (p.back d.hy p.xm (d.second _ xt)).resolve_right (by have := d.ne; have := p.ne; grind)

omit p d [DecidableRel G.Adj] [DecidableRel H.Adj] in
theorem outside {i} (m : i ∈ LowTriangle.rest X T y v) : i ≠ x ∧ i ≠ v ∧ i ≠ y ∧ i ∈ X := by
  have ha := mem_sdiff.mp m
  simp only [mem_insert,not_or] at ha
  exact ⟨fun eq => ha.2.2.2 (eq.symm ▸ xt),ha.2.2.1,ha.2.1,ha.1⟩

abbrev Far (X T : Finset V) (y v : V) := LowTriangle.rest X T y v

def Order (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (S B : Finset V) (y v : V) :=
  ∃ q r Z, insert q (insert r Z) ⊆ B ∧
    q ∈ lowPart G 4 S ∧ G.Adj q v ∧ r ∈ S ∧ G.Adj r q ∧
    (degIn G S r = 4 ∨ G.Adj r v) ∧
    (∀ z ∈ Z, {q,r} ⊆ anchors G S z) ∧
    anchors H B y ⊆ insert q (insert r Z)

include crit hv ch in
theorem cliqueOrder (cl : CliqueOn H (Far X T y v)) :
    Order G H S (Far X T y v) y v := by
  classical
  let B := Far X T y v
  let P := anchors H B v
  let Z := anchors H B y
  have j := d.reverse_join ch
  obtain ⟨_,_,_,ps,_⟩ := d.degrees ch (p.valid.cap _ d.hx) (p.valid.cap _ d.hy)
  have pp : P ⊆ B := filter_subset ..
  have zz : Z ⊆ B := filter_subset ..
  have vs {i} (m : i ∈ P) : G.Adj v i :=
    p.away d.hy (mem_sdiff.mp (pp m)).1 (p.notx hv) (outside xt (pp m)).1 (mem_anchors.mp m).2
  have existsLow : ∃ q ∈ P, q ∈ lowPart G 4 S := by
    by_contra! all
    have highs (i) (m : i ∈ P) : HighAt G S i := by
      have k := p.xs (mem_sdiff.mp (pp m)).1
      have := crit.min_degree k
      have := p.frame.cap _ k
      have a : degIn G S i ≠ 4 := fun e => all i m (mem_filter.mpr ⟨k,e⟩)
      exact ⟨k,by omega⟩
    have sub : insert v (T.erase x) ∪ P ⊆ anchors G R x := by
      refine union_subset (insert_subset (mem_anchors.mpr ⟨p.xr d.hy,(p.vx d xt).symm⟩) ?_) ?_
      · intro i m
        obtain ⟨ix,it⟩ := mem_erase.mp m
        exact mem_anchors.mpr ⟨p.xr (mem_filter.mp (d.low it)).1,p.real d xt it ix⟩
      intro i m
      exact mem_anchors.mpr ⟨p.xr (mem_sdiff.mp (pp m)).1,
        p.frame.cluster p.hx (highs i m) (p.high hv) (outside xt (pp m)).1.symm
          (p.vx d xt).symm (vs m).symm⟩
    have dis : Disjoint (insert v (T.erase x)) P := by
      apply Finset.disjoint_left.mpr
      intro i m n
      apply (mem_sdiff.mp (pp n)).2
      exact mem_insert_of_mem ((mem_insert.mp m).elim
        (fun e => mem_insert.mpr (.inl e)) (fun l => mem_insert_of_mem (mem_erase.mp l).2))
    have bound := (card_le_card sub).trans p.dx
    change P.card = 2 at ps
    rw [card_union_of_disjoint dis,ps,card_insert_of_notMem (by simp [d.y_out]),
        card_erase_of_mem xt,d.size] at bound
    omega
  obtain ⟨q,qm,ql⟩ := existsLow
  have one : (P.erase q).card = 1 := by rw [card_erase_of_mem qm]; exact congrArg (· - 1) ps
  obtain ⟨r,e⟩ := card_eq_one.mp one
  have eq : P = insert q {r} := by rw [← e,insert_erase qm]
  have rm : r ∈ P.erase q := by simp [e]
  obtain ⟨rq,rp⟩ := mem_erase.mp rm
  have edge {a b} (m : a ∈ B) (n : b ∈ B) (ne : a ≠ b) : G.Adj a b :=
    p.away (mem_sdiff.mp m).1 (mem_sdiff.mp n).1 (outside xt m).1 (outside xt n).1 (cl _ m _ n ne)
  refine ⟨q,r,Z,insert_subset (pp qm) (insert_subset (pp rp) zz),ql,(vs qm).symm,
    p.xs (mem_sdiff.mp (pp rp)).1,edge (pp rp) (pp qm) rq,.inr (vs rp).symm,?_,
    fun _ m => mem_insert_of_mem (mem_insert_of_mem m)⟩
  intro i m
  rw [← eq]
  intro k n
  have ne : i ≠ k := fun a => j.separate _ (zz m) (mem_anchors.mp m).2
    (a.symm ▸ (mem_anchors.mp n).2)
  exact mem_anchors.mpr ⟨p.xs (mem_sdiff.mp (pp n)).1,edge (zz m) (pp n) ne⟩

include ch crit hv no in
theorem order [Finite V] (ore : FiveOreOn H X) :
    Order G H S (Far X T y v) y v := by
  classical
  let B := Far X T y v
  let K := reduced H X T y v
  have cap := p.valid.cap
  have j := d.reverse_join ch
  obtain ⟨_,_,zs,_,_,_⟩ := d.degrees ch (cap _ d.hx) (cap _ d.hy)
  rcases (d.ore_reduce ch ore).has_terminal (d.cap ch cap)
    (d.covered_reduce ch cap p.valid.covered) with base|⟨U,a,b,t,da,db⟩
  · exact p.cliqueOrder crit ch d xt hv fun i m k n e => (j.interior _ m _ n).mp
      (base.2 _ (mem_insert_of_mem m) _ (mem_insert_of_mem n) e)
  obtain ⟨am,ah⟩ := (d.reduced_high ch cap).mp (show HighAt K (insert y B) a from ⟨t.hx,da⟩)
  obtain ⟨bm,bh⟩ := (d.reduced_high ch cap).mp (show HighAt K (insert y B) b from ⟨t.hy,db⟩)
  have edge {i k} (m : i ∈ B) (n : k ∈ B) (e : K.Adj i k) : G.Adj i k := by
    obtain ⟨l,_,_,im⟩ := outside xt m
    obtain ⟨r,_,_,km⟩ := outside xt n
    exact p.away im km l r ((j.interior _ m _ n).mp e)
  have yy : y ∈ U := by
    by_contra out
    have us : U ⊆ B := fun i m => (mem_insert.mp (mem_filter.mp (t.low m)).1).resolve_left
      (fun e => out (e ▸ m))
    exact no (expose crit p.frame (p.high ah) (p.high bh) t.ne
      (fun _ m => p.xs (mem_sdiff.mp (us m)).1) t.size
      (fun _ m _ n e => edge (us m) (us n) (t.clique _ m _ n e))
      (fun _ m => edge am (us m) (t.first _ m))
      (fun _ m => edge bm (us m) (t.second _ m)))
  have mis : ¬ H.Adj a b := mt (j.interior _ am _ bm).mpr t.missing
  let W := U.erase y
  have ws : W.card = 2 := by unfold W; rw [card_erase_of_mem yy,t.size]
  have wb : W ⊆ B := fun i m =>
    (mem_insert.mp (mem_filter.mp (t.low (mem_erase.mp m).2)).1).resolve_left (mem_erase.mp m).1
  have lowW {i} (m : i ∈ W) : i ∈ lowPart G 4 S :=
    cold crit p.frame (p.high ah) (p.high bh) t.ne (mt (p.same ah bh).mpr mis)
      (p.xs (mem_sdiff.mp (wb m)).1) (edge am (wb m) (t.first _ (mem_erase.mp m).2))
      (edge bm (wb m) (t.second _ (mem_erase.mp m).2))
  have cross : ∃ q ∈ W, H.Adj v q := by
    by_contra! avoid
    have full : W = anchors H B y := by
      refine eq_of_subset_of_card_le ?_ (zs.le.trans ws.ge)
      intro i m
      exact mem_anchors.mpr ⟨wb m,((j.split _ (wb m)).mp
        (t.clique _ yy _ (mem_erase.mp m).2 (mem_erase.mp m).1.symm)).resolve_right (avoid _ m)⟩
    have va := ((j.split _ am).mp (t.first _ yy).symm).resolve_left (fun e =>
      t.x_out (mem_erase.mp (show a ∈ W by rw [full]; exact mem_anchors.mpr ⟨am,e⟩)).2)
    have vb := ((j.split _ bm).mp (t.second _ yy).symm).resolve_left (fun e =>
      t.y_out (mem_erase.mp (show b ∈ W by rw [full]; exact mem_anchors.mpr ⟨bm,e⟩)).2)
    exact mis (p.valid.cluster ah bh hv t.ne va.symm vb.symm)
  obtain ⟨q,qm,qv⟩ := cross
  obtain ⟨r,rm⟩ := card_eq_one.mp (show (W.erase q).card = 1 by rw [card_erase_of_mem qm,ws])
  have ww : W = {q,r} := by rw [← rm,insert_erase qm]
  obtain ⟨rq,rw'⟩ := mem_erase.mp (show r ∈ W.erase q by simp [rm])
  have qt := (mem_erase.mp qm).2
  have rt := (mem_erase.mp rw').2
  refine ⟨q,r,{a,b},insert_subset (wb qm) (insert_subset (wb rw')
    (insert_subset am (singleton_subset_iff.mpr bm))),lowW qm,
    (p.away d.hy (mem_sdiff.mp (wb qm)).1 (p.notx hv) (outside xt (wb qm)).1 qv).symm,
    (mem_filter.mp (lowW rw')).1,edge (wb rw') (wb qm) (t.clique _ rt _ qt rq),
    .inl (mem_filter.mp (lowW rw')).2,?_,?_⟩
  · intro i m
    rw [← ww]
    intro k n
    refine mem_anchors.mpr ⟨(mem_filter.mp (lowW n)).1,?_⟩
    rcases mem_insert.mp m with rfl|m
    · exact edge am (wb n) (t.first _ (mem_erase.mp n).2)
    rw [mem_singleton.mp m]
    exact edge bm (wb n) (t.second _ (mem_erase.mp n).2)
  intro i m
  obtain ⟨im,e⟩ := mem_anchors.mp m
  have k : i ∈ anchors K (insert y B) y :=
    mem_anchors.mpr ⟨mem_insert_of_mem im,(j.split _ im).mpr (.inl e)⟩
  rw [t.neighbors yy] at k
  obtain ⟨iy,m'⟩ := mem_erase.mp k
  rcases mem_insert.mp m' with rfl|u
  · simp
  rcases mem_insert.mp u with rfl|u
  · simp
  have iw : i ∈ W := mem_erase.mpr ⟨iy,u⟩
  rw [ww] at iw
  simp only [mem_insert,mem_singleton] at iw ⊢
  tauto

include ch crit hv hy no in
theorem finish [Finite V] (ore : FiveOreOn H X) : False := by
  let B := LowTriangle.rest X T y v
  obtain ⟨q,r,Z,sub,ql,qv,rs,rq,rl,zp,gone⟩ := p.order crit ch no d xt hv ore
  have cap := p.valid.cap
  classical
  obtain ⟨_,_,zsize,psize,_⟩ := d.degrees ch (cap _ d.hx) (cap _ d.hy)
  have tm {i} (m : i ∈ T) : i ∈ X := (mem_filter.mp (d.low m)).1
  have ym {i} (m : i ∈ T.erase x) : G.Adj y i :=
    p.away d.hx (tm (mem_erase.mp m).2) (p.notx hy) (mem_erase.mp m).1
      (d.first _ (mem_erase.mp m).2)
  have vm {i} (m : i ∈ T.erase x) : G.Adj v i :=
    p.away d.hy (tm (mem_erase.mp m).2) (p.notx hv) (mem_erase.mp m).1
      (d.second _ (mem_erase.mp m).2)
  have ms {i} (m : i ∈ T.erase x) := p.xs (tm (mem_erase.mp m).2)
  refine peel crit p.frame p.hx.1 p.hy.1 (p.xs d.hy) p.ne p.miss (p.vx d xt).symm d.ne
    (D := T.erase x) (by rw [card_erase_of_mem xt,d.size])
    (fun _ m => cold crit p.frame p.hy (p.high hv) d.ne
      (mt (p.same hy hv).mpr d.missing) (ms m) (ym m) (vm m))
    (fun _ m _ n e => p.away (tm (mem_erase.mp m).2) (tm (mem_erase.mp n).2)
      (mem_erase.mp m).1 (mem_erase.mp n).1 (d.clique _ (mem_erase.mp m).2 _ (mem_erase.mp n).2 e))
    (fun _ m => mem_anchors.mpr ⟨ms m,p.real d xt (mem_erase.mp m).2 (mem_erase.mp m).1⟩)
    (fun _ m => mem_anchors.mpr ⟨ms m,ym m⟩) (fun _ m => mem_anchors.mpr ⟨ms m,vm m⟩)
    ql qv rs rq rl zp (fun _ m => p.xs (mem_sdiff.mp
      (sub (mem_insert_of_mem (mem_insert_of_mem m)))).1)
    (fun m => (outside xt (sub m)).1 rfl) (fun m => (outside xt (sub m)).2.2.1 rfl)
    (P := anchors H B y) zsize ?_ ?_ gone
  · intro i m
    obtain ⟨ib,e⟩ := mem_anchors.mp m
    obtain ⟨ix,_,_,im⟩ := outside xt ib
    exact mem_anchors.mpr ⟨p.xs im,p.away d.hx im (p.notx hy) ix e⟩
  exact Finset.disjoint_left.mpr fun i m n => (mem_sdiff.mp (mem_anchors.mp n).1).2
    (mem_insert_of_mem (mem_insert_of_mem (mem_erase.mp m).2))

include crit ch in
omit d xt in
theorem transfer [Finite V] (ih : Smaller V S.card) : HasTerminal G S := by
  have ore := ih H X ((card_le_card p.xr).trans_lt (card_lt_card p.sub)) ch p.valid
  by_contra out
  obtain ⟨U,w,u,l,a,b⟩ := p.cut crit out ore
  exact p.finish crit ch out u l a b ore

end Patch

/-- Inductive step. One of the two highs has at least two neighbors
outside the colored set, the other at least one. -/
theorem terminal [Finite V] (crit : CriticalOn G S) (f : Frame G S)
    (ih : Smaller V S.card) (sub : R ⊂ S) (hx : HighAt G S x) (hy : HighAt G S y)
    (dx : degIn G R x ≤ 3) (dy : degIn G R y ≤ 4) (a : ForcedPair G R x y) :
    HasTerminal G S := by
  classical
  obtain ⟨X,H,p,ch⟩ := extract crit f sub hx hy dx dy a
  exact p.transfer crit ch ih

end BK9.V3.Agreement

namespace BK9.V3.Agreement
open Finset SimpleGraph LowTriangle
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {S R T : Finset V} {x y : V}

theorem descend (crit : CriticalOn G S) (f : Frame G S) (ih : Smaller V S.card)
    (t : HasTerminal G S) : FiveOreOn G S := by
  classical
  obtain ⟨U,a,b,d,da,db⟩ := t
  let B := LowTriangle.rest S U a b
  let K := reduced G S U a b
  have j := d.reverse_join crit
  have high {i} (h : HighAt K (insert a B) i) := (d.reduced_high crit f.cap).mp h
  apply d.reverse_ore crit
  apply ih _ _ (by have := d.size_reduction crit; omega) (d.critical crit)
  refine ⟨d.cap crit f.cap,?_,?_⟩
  · intro i k z hi hk hz ne l r
    obtain ⟨im,ih'⟩ := high hi
    obtain ⟨km,kh⟩ := high hk
    obtain ⟨zm,zh⟩ := high hz
    exact (j.interior _ im _ km).mpr (f.cluster ih' kh zh ne
      ((j.interior _ im _ zm).mp l) ((j.interior _ km _ zm).mp r))
  intro Q hq size cl z zm zo i im k km l r
  have sub : Q ⊆ B := fun _ m => (high (hq _ m)).1
  have hh := fun i m => (high (hq i m)).2
  have gc : CliqueOn G Q := fun _ m _ n e =>
    (j.interior _ (sub m) _ (sub n)).mp (cl _ m _ n e)
  rcases mem_insert.mp zm with eq|zb
  · subst z
    obtain ⟨_,_,ca,cb,_⟩ := d.degrees crit (f.cap _ d.hx) (f.cap _ d.hy)
    have no {w} (few : degIn G B w = 2) (hw : HighAt G S w) (wo : w ∉ Q) (wi : G.Adj w i) : False := by
      have small : Q ⊆ anchors G B w := by
        intro u m
        refine mem_anchors.mpr ⟨sub m,?_⟩
        by_cases e : u = i
        · exact e.symm ▸ wi
        exact f.cluster hw (hh _ m) (hh _ im) (fun e => wo (e.symm ▸ m)) wi (gc _ m _ im e)
      have le : 4 ≤ degIn G B w := size ▸ card_le_card small
      omega
    rcases (j.split _ (sub im)).mp l with a'|b'
    · exact (no ca ⟨d.hx,da⟩ (fun h => j.x_out (sub h)) a').elim
    · exact (no cb ⟨d.hy,db⟩ (fun h => j.y_out (sub h)) b').elim
  exact f.single hh size gc _ (mem_sdiff.mp zb).1 zo _ im _ km
    ((j.interior _ zb _ (sub im)).mp l) ((j.interior _ zb _ (sub km)).mp r)

/-- In a least counterexample no such agreement survives. -/
theorem forced_ore [Finite V] (crit : CriticalOn G S) (f : Frame G S)
    (ih : Smaller V S.card) (sub : R ⊂ S) (hx : HighAt G S x) (hy : HighAt G S y)
    (dx : degIn G R x ≤ 3) (dy : degIn G R y ≤ 4) (a : ForcedPair G R x y) :
    FiveOreOn G S :=
  descend crit f ih (terminal crit f ih sub hx hy dx dy a)

end BK9.V3.Agreement
