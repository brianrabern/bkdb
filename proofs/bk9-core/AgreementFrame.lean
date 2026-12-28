import LowSplit
import ForcedEdge

/-! Persistent equalities and terminal triangles in the class of Conjecture 12.1. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G H : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel H.Adj] {S R X D : Finset V} {x y v : V}

structure Frame (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Prop where
  cap : ∀ v ∈ S, degIn G S v ≤ 5
  cluster : ∀ {a b c}, HighAt G S a → HighAt G S b → HighAt G S c →
    a ≠ b → G.Adj a c → G.Adj b c → G.Adj a b
  single : ∀ {Q : Finset V}, (∀ u ∈ Q, HighAt G S u) → Q.card = 4 → CliqueOn G Q →
    ∀ z ∈ S, z ∉ Q → ∀ a ∈ Q, ∀ b ∈ Q, G.Adj z a → G.Adj z b → a = b

def Smaller (V : Type*) [DecidableEq V] (n : ℕ) : Prop :=
  ∀ (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V), X.card < n →
    CriticalOn H X → Frame H X → FiveOreOn H X

omit [DecidableEq V] in
theorem Frame.covered (f : Frame G S) : SquareCovered G S := by
  intro a b u w sq
  exact (sq.missing₁ (f.cluster sq.ha sq.hb sq.hx sq.ab sq.ax sq.bx)).elim

/-- A critical witness using at most the new edge xy. -/
structure Patch (G H : SimpleGraph V) [DecidableRel G.Adj] (S R X : Finset V) (x y : V) :
    Prop where
  frame : Frame G S
  sub : R ⊂ S
  xr : X ⊆ R
  hx : HighAt G S x
  hy : HighAt G S y
  xm : x ∈ X
  ym : y ∈ X
  dx : degIn G R x ≤ 4
  thin : ∃ U : Finset V, U.card ≤ 4 ∧ ∀ w ∈ X, H.Adj x w → w ∈ U
  dy : degIn G R y ≤ 4
  ne : x ≠ y
  miss : ¬ G.Adj x y
  back : ∀ {a b}, a ∈ X → b ∈ X → H.Adj a b →
    G.Adj a b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x)

namespace Patch
variable (p : Patch G H S R X x y)
include p
omit [DecidableEq V] [DecidableRel H.Adj] in
theorem xs : X ⊆ S := p.xr.trans p.sub.1

theorem ends : degIn H X x ≤ 4 ∧ degIn H X y ≤ 5 := by
  obtain ⟨U,k,t⟩ := p.thin
  have a : anchors H X x ⊆ U := fun _ m => t _ (mem_anchors.mp m).1 (mem_anchors.mp m).2
  have b : anchors H X y ⊆ insert x (anchors G R y) := by
    intro w hw
    obtain ⟨m,e⟩ := mem_anchors.mp hw
    rcases p.back p.ym m e with g|⟨_,rfl⟩|⟨_,rfl⟩
    · exact mem_insert_of_mem (mem_anchors.mpr ⟨p.xr m,g⟩)
    · exact (e.ne rfl).elim
    · simp
  exact ⟨(card_le_card a).trans k,
    (card_le_card b).trans ((card_insert_le ..).trans (Nat.add_le_add_right p.dy 1))⟩

omit [DecidableEq V] in
theorem old (m : v ∈ X) (a : v ≠ x) (b : v ≠ y) :
    anchors H X v ⊆ anchors G S v := by
  intro w hw
  obtain ⟨n,e⟩ := mem_anchors.mp hw
  exact mem_anchors.mpr ⟨p.xs n,(p.back m n e).resolve_right (by tauto)⟩

theorem high (h : HighAt H X v) : HighAt G S v := by
  by_cases a : v = x
  · exact a.symm ▸ p.hx
  by_cases b : v = y
  · exact b.symm ▸ p.hy
  exact ⟨p.xs h.1,le_antisymm (p.frame.cap _ (p.xs h.1))
    (h.2 ▸ (show degIn H X v ≤ degIn G S v from card_le_card (p.old h.1 a b)))⟩

theorem notx (h : HighAt H X v) : v ≠ x := by
  rintro rfl
  have := p.ends.1
  have := h.2
  omega

theorem same {a b : V} (u : HighAt H X a) (w : HighAt H X b) :
    H.Adj a b ↔ G.Adj a b := by
  have k {i j : V} (m : HighAt H X i) (n : HighAt H X j) (d : i ≠ y) (e : G.Adj i j) :
      H.Adj i j := by
    have eq : anchors H X i = anchors G S i :=
      eq_of_subset_of_card_le (p.old m.1 (p.notx m) d) ((p.high m).2.trans m.2.symm).le
    exact (mem_anchors.mp (eq.symm ▸ (show j ∈ anchors G S i from
      mem_anchors.mpr ⟨(p.high n).1,e⟩) : j ∈ anchors H X i)).2
  constructor
  · exact fun e => (p.back u.1 w.1 e).resolve_right (by have := p.notx u; have := p.notx w; tauto)
  intro e
  by_cases d : a = y
  · exact (k w u (by grind) e.symm).symm
  exact k u w d e

theorem valid : Frame H X := by
  constructor
  · intro i m
    by_cases a : i = x
    · subst i; exact p.ends.1.trans (by decide)
    by_cases b : i = y
    · subst i; exact p.ends.2
    exact (card_le_card (p.old m a b)).trans (p.frame.cap _ (p.xs m))
  · intro a b c u w t d l r
    exact (p.same u w).mpr (p.frame.cluster (p.high u) (p.high w) (p.high t) d
      ((p.same u t).mp l) ((p.same w t).mp r))
  intro Q high size cl z zm zo a am b bm za zb
  have hc : CliqueOn G Q := fun i hi j hj d =>
    (p.same (high _ hi) (high _ hj)).mp (cl _ hi _ hj d)
  by_contra ne
  have oldEdge {i j} (hi : i ∈ Q) (hj : j ∈ Q) (ij : i ≠ j) (l : H.Adj z i)
      (r : H.Adj z j) : G.Adj z i := by
    rcases p.back zm (high _ hi).1 l with g|⟨rfl,rfl⟩|⟨_,eq⟩
    · exact g
    · have e : G.Adj z j := (p.back zm (high _ hj).1 r).resolve_right
        (by have := p.notx (high _ hj); grind)
      exact (p.miss (p.frame.cluster p.hx p.hy (p.high (high _ hj))
        (fun k => zo (k.symm ▸ hi)) e (hc _ hi _ hj ij))).elim
    exact (p.notx (high _ hi) eq).elim
  exact ne (p.frame.single (fun i m => p.high (high i m)) size hc z (p.xs zm) zo
    _ am _ bm (oldEdge am bm ne za zb) (oldEdge bm am (Ne.symm ne) zb za))
end Patch

theorem extract [Finite V] (h : CriticalOn G S) (f : Frame G S)
    (sub : R ⊂ S) (hx : HighAt G S x) (hy : HighAt G S y)
    (dx : degIn G R x ≤ 3) (dy : degIn G R y ≤ 4) (a : ForcedPair G R x y) :
    ∃ X H, Patch G H S R X x y ∧ CriticalOn H X := by
  classical
  have col := h.colour_proper sub
  have e := a.missing col
  obtain ⟨X,xr,H,le,cr,_⟩ := exists_criticalOn (e.bad a)
  have back {u v} (m : u ∈ X) (n : v ∈ X) (g : H.Adj u v) :=
    ((e.adj _ (xr m) _ (xr n)).mp (le g)).imp_right Sym2.eq_iff.mp
  have both : x ∈ X ∧ y ∈ X := by
    by_contra no
    apply cr.bad
    apply colOn_of_subgraph col xr
    intro u m v n g
    exact (back m n g).resolve_right (by grind)
  refine ⟨X,H,⟨f,sub,xr,hx,hy,both.1,both.2,dx.trans (by decide),?_,dy,e.ne,e.missing,back⟩,cr⟩
  refine ⟨insert y (anchors G R x),(card_insert_le ..).trans (Nat.add_le_add_right dx 1),?_⟩
  intro w m g
  rcases back both.1 m g with old|⟨_,rfl⟩|⟨_,rfl⟩
  · exact mem_insert_of_mem (mem_anchors.mpr ⟨xr m,old⟩)
  · simp
  exact (g.ne rfl).elim

end BK9.V3.Agreement
