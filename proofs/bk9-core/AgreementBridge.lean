import AgreementBoundary

/-! The only remaining certificate for a persistent pair of high contacts
in a least counterexample has both ends saturated. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] [Finite V] {G H : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel H.Adj] {S R X : Finset V} {x y v : V}

structure Witness (G H : SimpleGraph V) [DecidableRel G.Adj] (S R X : Finset V) (x y : V) :
    Prop where
  least : Least G S
  sub : R ⊂ S
  xr : X ⊆ R
  crit : CriticalOn H X
  hx : HighAt G S x
  hy : HighAt G S y
  xm : x ∈ X
  ym : y ∈ X
  dx : degIn G R x ≤ 4
  dy : degIn G R y ≤ 4
  miss : ¬ G.Adj x y
  new : H.Adj x y
  back : ∀ {a b}, a ∈ X → b ∈ X → H.Adj a b →
    G.Adj a b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x)

namespace Witness
variable (w : Witness G H S R X x y)
include w
omit [Finite V] [DecidableRel H.Adj] in
theorem swap : Witness G H S R X y x :=
  ⟨w.least,w.sub,w.xr,w.crit,w.hy,w.hx,w.ym,w.xm,w.dy,w.dx,
    fun e => w.miss e.symm,w.new.symm,fun a b e => (w.back a b e).imp_right Or.symm⟩

theorem saturated : HighAt H X x ∧ anchors H X x = insert y (anchors G R x) := by
  have inc : anchors H X x ⊆ insert y (anchors G R x) := by
    intro i m
    obtain ⟨n,e⟩ := mem_anchors.mp m
    rcases w.back w.xm n e with g|⟨_,rfl⟩|⟨_,rfl⟩
    · exact mem_insert_of_mem (mem_anchors.mpr ⟨w.xr n,g⟩)
    · simp
    exact (e.ne rfl).elim
  have lo : 5 ≤ #(anchors H X x) := by
    by_contra! k
    have p : Patch G H S R X x y :=
      ⟨w.least.frame,w.sub,w.xr,w.hx,w.hy,w.xm,w.ym,w.dx,
       ⟨anchors H X x,by omega,fun _ m e => mem_anchors.mpr ⟨m,e⟩⟩,
       w.dy,w.new.ne,w.miss,w.back⟩
    exact w.least.non (descend w.least.crit w.least.frame w.least.ih
      (p.transfer w.least.crit w.crit w.least.ih))
  have hi := (card_insert_le y (anchors G R x)).trans (Nat.add_le_add_right w.dx 1)
  exact ⟨⟨w.xm,le_antisymm ((card_le_card inc).trans hi) lo⟩,
    eq_of_subset_of_card_le inc (hi.trans lo)⟩

omit [Finite V] in
theorem old (m : v ∈ X) (vx : v ≠ x) (vy : v ≠ y) :
    anchors H X v ⊆ anchors G S v := by
  intro i n
  obtain ⟨k,e⟩ := mem_anchors.mp n
  exact mem_anchors.mpr ⟨w.sub.1 (w.xr k),(w.back m k e).resolve_right (by tauto)⟩

omit [Finite V] in
theorem high (h : HighAt H X v) : HighAt G S v := by
  by_cases a : v = x
  · exact a.symm ▸ w.hx
  by_cases b : v = y
  · exact b.symm ▸ w.hy
  have m := w.sub.1 (w.xr h.1)
  exact ⟨m,le_antisymm (w.least.frame.cap _ m) (h.2.ge.trans (card_le_card (w.old h.1 a b)))⟩

theorem cap : ∀ i ∈ X, degIn H X i ≤ 5 := by
  intro i m
  by_cases a : i = x
  · subst i; exact w.saturated.1.2.le
  by_cases b : i = y
  · subst i; exact w.swap.saturated.1.2.le
  exact (card_le_card (w.old m a b)).trans (w.least.frame.cap _ (w.sub.1 (w.xr m)))

theorem keep {a b} (ha : HighAt H X a) (m : b ∈ X) (e : G.Adj a b) : H.Adj a b := by
  have hit : b ∈ anchors G R a := mem_anchors.mpr ⟨w.xr m,e⟩
  suffices b ∈ anchors H X a from (mem_anchors.mp this).2
  by_cases ax : a = x
  · subst a; rw [w.saturated.2]; exact mem_insert_of_mem hit
  by_cases ay : a = y
  · subst a; rw [w.swap.saturated.2]; exact mem_insert_of_mem hit
  rw [eq_of_subset_of_card_le (w.old ha.1 ax ay) ((w.high ha).2.trans ha.2.symm).le]
  exact mem_anchors.mpr ⟨w.sub.1 (w.xr m),e⟩

/-- Any induced path of length two on highs must be centered at x or y.
An induced square would have two nonadjacent centers. -/
theorem center {a b c} (ha : HighAt H X a) (hb : HighAt H X b) (hc : HighAt H X c)
    (d : a ≠ b) (no : ¬ H.Adj a b) (l : H.Adj a c) (r : H.Adj b c) :
    c = x ∨ c = y := by
  by_contra outside
  have u := (w.back ha.1 hc.1 l).resolve_right (by tauto)
  have t := (w.back hb.1 hc.1 r).resolve_right (by tauto)
  exact no (w.keep ha hb.1 (w.least.frame.cluster (w.high ha) (w.high hb) (w.high hc) d u t))

theorem covered : SquareCovered H X := by
  intro a b c d k
  have u := w.center k.ha k.hb k.hx k.ab k.missing₁ k.ax k.bx
  have t := w.center k.ha k.hb k.hy k.ab k.missing₁ k.ay k.by'
  have := k.xy
  have := k.missing₂
  have := w.new
  have := w.new.symm
  grind

theorem nonOre : ¬ FiveOreOn H X := by
  intro ore
  rcases ore.has_terminal w.cap w.covered with ⟨sz,cl⟩|⟨T,a,b,d,u,t⟩
  · exact w.crit.no_high_five Subset.rfl sz cl w.xm w.saturated.1.2.ge
  have tm {i} (m : i ∈ T) := (mem_filter.mp (d.low m)).1
  have edge {i j} (m : i ∈ T) (n : j ∈ X) (e : H.Adj i j) : G.Adj i j := by
    have z := (mem_filter.mp (d.low m)).2
    have l := w.saturated.1.2
    have r := w.swap.saturated.1.2
    have ix : i ≠ x := by rintro rfl; omega
    have iy : i ≠ y := by rintro rfl; omega
    exact (w.back (tm m) n e).resolve_right (by tauto)
  have h := expose w.least.crit w.least.frame (w.high ⟨d.hx,u⟩) (w.high ⟨d.hy,t⟩)
    d.ne (fun _ m => w.sub.1 (w.xr (tm m))) d.size
    (fun _ m _ n e => edge m (tm n) (d.clique _ m _ n e))
    (fun _ m => (edge m d.hx (d.first _ m).symm).symm)
    (fun _ m => (edge m d.hy (d.second _ m).symm).symm)
  exact w.least.non (descend w.least.crit w.least.frame w.least.ih h)

theorem notFrame : ¬ Frame H X := fun f =>
  w.nonOre (w.least.ih H X ((card_le_card w.xr).trans_lt (card_lt_card w.sub)) w.crit f)

omit [Finite V] in
theorem alone {i} (m : HighAt H X i) (a : G.Adj x i) (b : G.Adj y i) : False :=
  w.miss (w.least.frame.cluster w.hx w.hy (w.high m) w.new.ne a b)

/-- The bridge has no common high neighbor and cannot be used by any
high four-clique. Nor can it create a second contact on an old four. -/
theorem single {Q : Finset V} (high : ∀ i ∈ Q, HighAt H X i) (sz : Q.card = 4)
    (cl : CliqueOn H Q) (z) (zm : z ∈ X) (zo : z ∉ Q)
    (a) (am : a ∈ Q) (b) (bm : b ∈ Q) (za : H.Adj z a) (zb : H.Adj z b) : a = b := by
  have adj {i j k} (m : HighAt H X i) (n : HighAt H X j) (o : HighAt H X k)
      (l : H.Adj i k) (r : H.Adj j k) (e : H.Adj i j) : G.Adj i j := by
    rcases w.back m.1 n.1 e with old|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact old
    · exact (w.alone o ((w.back m.1 o.1 l).resolve_right (by have := e.ne; have := r.ne; grind))
        ((w.back n.1 o.1 r).resolve_right (by have := e.ne; have := l.ne; grind))).elim
    exact (w.alone o ((w.back n.1 o.1 r).resolve_right (by have := e.ne; have := l.ne; grind))
      ((w.back m.1 o.1 l).resolve_right (by have := e.ne; have := r.ne; grind))).elim
  have gc : CliqueOn G Q := by
    intro i im j jm d
    obtain ⟨k,km,no⟩ := exists_mem_notMem_of_card_lt_card
      ((card_pair d).trans_lt (show 2 < Q.card by omega))
    simp only [mem_insert,mem_singleton,not_or] at no
    exact adj (high _ im) (high _ jm) (high _ km) (cl _ im _ km (Ne.symm no.1))
      (cl _ jm _ km (Ne.symm no.2)) (cl _ im _ jm d)
  by_contra ne
  have zh : ¬ HighAt H X z := fun h => ne (w.least.frame.single
    (fun _ m => w.high (high _ m)) sz gc z (w.high h).1 zo _ am _ bm
    (adj h (high _ am) (high _ bm) zb (cl _ am _ bm ne) za)
    (adj h (high _ bm) (high _ am) za (cl _ bm _ am (Ne.symm ne)) zb))
  have zx : z ≠ x := fun eq => zh (eq.symm ▸ w.saturated.1)
  have zy : z ≠ y := fun eq => zh (eq.symm ▸ w.swap.saturated.1)
  exact ne (w.least.frame.single (fun _ m => w.high (high _ m)) sz gc z
    (w.sub.1 (w.xr zm)) zo _ am _ bm
    ((w.back zm (high _ am).1 za).resolve_right (by tauto))
    ((w.back zm (high _ bm).1 zb).resolve_right (by tauto)))

/-- At least one endpoint still has a high neighbor from its old clique.
That neighbor has lost no edge at all. -/
theorem neighbor : ∃ z, HighAt H X z ∧ (G.Adj x z ∨ G.Adj y z) := by
  by_contra! none
  apply w.notFrame
  refine ⟨w.cap,?_,fun h s c => w.single h s c⟩
  intro a b c ha hb hc d l r
  by_contra miss
  have left := w.back ha.1 hc.1 l
  have right := w.back hb.1 hc.1 r
  have na := none a ha
  have nb := none b hb
  have sa := @SimpleGraph.adj_comm V G a c
  have sb := @SimpleGraph.adj_comm V G b c
  rcases w.center ha hb hc d miss l r with k|k <;> grind

end Witness

theorem Least.witness (h : Least G S) (sub : R ⊂ S) (hx : HighAt G S x) (hy : HighAt G S y)
    (dx : degIn G R x ≤ 4) (dy : degIn G R y ≤ 4) (a : ForcedPair G R x y) :
    ∃ X H, Witness G H S R X x y := by
  classical
  have col := h.crit.colour_proper sub
  have e := a.missing col
  obtain ⟨X,xr,H,le,cr,_⟩ := exists_criticalOn (e.bad a)
  have back {u v} (m : u ∈ X) (n : v ∈ X) (g : H.Adj u v) :=
    ((e.adj _ (xr m) _ (xr n)).mp (le g)).imp_right Sym2.eq_iff.mp
  have both : x ∈ X ∧ y ∈ X ∧ H.Adj x y := by
    by_contra no
    apply cr.bad
    apply colOn_of_subgraph col xr
    intro u m v n g
    exact (back m n g).resolve_right (by have := g.symm; grind)
  exact ⟨X,H,h,sub,xr,cr,hx,hy,both.1,both.2.1,dx,dy,e.missing,both.2.2,back⟩

end BK9.V3.Agreement
