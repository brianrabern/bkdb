import AgreementFrozen

/-! Two components cannot ask for compatible repetitions. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S R W D A : Finset V} {x y z i u v : V} {c : V → ℕ}

variable {U T : Finset V}

structure Request (G : SimpleGraph V) (W D : Finset V) (x y : V) : Prop where
  l : x ∈ W
  r : y ∈ W
  sep : ¬Reach G W x y
  row : ∃ i ∈ D, G.Adj i x ∧ G.Adj i y

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem Request.flip (a : Request G W D x y) : Request G W D y x := by
  obtain ⟨j,m,e,f⟩ := a.row
  exact ⟨a.r,a.l,fun g => a.sep (Reach.symm g a.r),j,m,f,e⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem Request.align (a : Request G W D x y) (hc : FourOn G W c) :
    ∃ d, FourOn G W d ∧ d x = d y := by
  refine ⟨_,swapShore hc x (hc.bound _ a.l) (hc.bound _ a.r),?_⟩
  simp only [ite_eq_left (show Reach G W x x from .refl),ite_eq_right a.sep,
    Equiv.swap_apply_left]

structure Duo (G : SimpleGraph V) [DecidableRel G.Adj] (S T D U : Finset V) : Prop where
  crit : CriticalOn G S
  first : Piece G S T D
  second : Piece G S T U
  cover : ∀ A ∈ components G T, A = D ∨ A = U

namespace Duo
open Reopen.Door.Clear.Tri Reopen.Door.Clear.Tri.Signed
variable (p : Duo G S T D U)
include p

theorem flip : Duo G S T U D := ⟨p.crit,p.second,p.first,fun A a => (p.cover A a).symm⟩

theorem pin (a : Request G (S \ T) D x y) (hc : FourOn G (S \ T) c) (eq : c x = c y) :
    Frozen G S T U c {c x} := by
  obtain ⟨j,m,e,f⟩ := a.row
  refine ⟨p.second,hc,?_⟩
  intro d hd same good
  have de : d x = d y := ((same x a.l _ (mem_singleton_self _)).mp rfl).trans
    ((same y a.r _ (mem_singleton_self _)).mp eq.symm).symm
  have left : ListCol G D (residual G S T d) := by
    by_contra bad
    exact a.sep (by
      have h := p.first.inj bad m (mem_anchors.mpr ⟨a.l,e⟩) (mem_anchors.mpr ⟨a.r,f⟩) de
      rw [h])
  have all : ListCol G T (residual G S T d) := by
    apply byRegion
    intro A n
    rcases p.cover A n with rfl|rfl
    · exact left
    exact good
  obtain ⟨g,hg,_⟩ := restore hd all
  exact p.crit.bad ⟨g,hg.bound,hg.valid⟩

theorem aligned (a : Request G (S \ T) D x y) :
    ∃ c, FourOn G (S \ T) c ∧ c x = c y := by
  obtain ⟨j,m,_⟩ := a.row
  obtain ⟨c,l,r⟩ := p.crit.colour_proper
    (sdiff_ssubset p.first.sub ⟨j,p.first.inside m⟩)
  exact a.align (show FourOn G (S \ T) c from ⟨l,r⟩)

theorem hit (a : Request G (S \ T) D x y) (b : Request G (S \ T) U u v)
    (hc : FourOn G (S \ T) c) (eq : c x = c y) :
    (c u = c x ∨ c v = c x) ∧ c u ≠ c v := by
  obtain ⟨j,m,e,f⟩ := b.row
  simpa only [mem_singleton] using (p.pin a hc eq).clash
    (mem_anchors.mpr ⟨b.l,e⟩) (mem_anchors.mpr ⟨b.r,f⟩) m b.sep

theorem side (a : Request G (S \ T) D x y) (b : Request G (S \ T) U u v) :
    Reach G (S \ T) u x ∨ Reach G (S \ T) u y := by
  by_contra! no
  obtain ⟨c,hc,eq⟩ := p.aligned a
  have sw := swapShore hc u (hc.bound _ b.l) (hc.bound _ b.r)
  have d := (p.hit a b sw (by simp only [ite_eq_right no.1,ite_eq_right no.2,eq])).2
  exact d (by simp only [ite_eq_left (show Reach G (S \ T) u u from .refl),
    ite_eq_right b.sep,Equiv.swap_apply_left])

theorem shared (a : Request G (S \ T) D x y) (b : Request G (S \ T) U u v)
    (ux : Reach G (S \ T) u x) (vy : Reach G (S \ T) v y)
    (complete : ∀ i ∈ S \ T, ∀ j ∈ S \ T, Reach G (S \ T) i j → i ≠ j → G.Adj i j) :
    (u = x ∧ v ≠ y) ∨ (u ≠ x ∧ v = y) := by
  obtain ⟨c,hc,eq⟩ := p.aligned a
  obtain ⟨h,d⟩ := p.hit a b hc eq
  rcases h with l|r
  · have e : u = x := by
      by_contra ne
      exact hc.valid _ b.l _ a.l (complete _ b.l _ a.l ux ne) l
    exact .inl ⟨e,fun g => d (l.trans (eq.trans (congrArg c g.symm)))⟩
  have e : v = y := by
    by_contra ne
    exact hc.valid _ b.r _ a.r (complete _ b.r _ a.r vy ne) (r.trans eq)
  exact .inr ⟨fun g => d ((congrArg c g).trans r.symm),e⟩

end Duo
end BK9.V3.Agreement
