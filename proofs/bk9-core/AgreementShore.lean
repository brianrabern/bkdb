import AgreementBranches

/-! A connected separator between agreeing vertices. Any exterior
contact meeting the other shore at a row is pinned to its own end. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {R W D : Finset V} {x y u v i : V} {c : V → ℕ}

omit [DecidableRel G.Adj] [DecidableEq V] [Fintype V] in
theorem swapShore (hc : FourOn G W c) (x : V) {a b : ℕ} (l : a < 4) (r : b < 4) :
    FourOn G W (fun u => if Reach G W x u then Equiv.swap a b (c u) else c u) := by
  constructor
  · intro i m
    split
    · by_cases k : c i = a
      · rw [k,Equiv.swap_apply_left]; exact r
      by_cases t : c i = b
      · rw [t,Equiv.swap_apply_right]; exact l
      rw [Equiv.swap_apply_of_ne_of_ne k t]
      exact hc.bound _ m
    exact hc.bound _ m
  intro i m j n e
  have d := hc.valid i m j n e
  split_ifs with h k k
  · exact (Equiv.swap a b).injective.ne d
  · exact (k (h.tail ⟨e,n⟩)).elim
  · exact (h (k.tail ⟨e.symm,m⟩)).elim
  exact d

structure Shore (G : SimpleGraph V) [DecidableRel G.Adj] (R D : Finset V) (x y : V) : Prop where
  pin : ForcedPair G R x y
  sub : D ⊆ R
  cn : ConnOn G D
  lo : ∀ i ∈ D, degIn G R i ≤ 4
  mx : x ∈ R \ D
  my : y ∈ R \ D
  sep : ¬ Reach G (R \ D) x y

namespace Shore
variable (p : Shore G R D x y)
include p
omit [Fintype V] in
theorem rev : Shore G R D y x :=
  ⟨⟨p.pin.2.1,p.pin.1,p.pin.2.2.1.symm,fun _ g => (p.pin.2.2.2 _ g).symm⟩,
    p.sub,p.cn,p.lo,p.my,p.mx,fun e => p.sep (Reach.symm e p.my)⟩

omit [Fintype V] in
theorem piece : Piece G R D D := ⟨p.sub,Subset.rfl,p.cn,fun _ _ _ m _ => m,p.lo⟩

omit [Fintype V] in
theorem blocked (hc : FourOn G (R \ D) c) (d : c x ≠ c y) :
    ¬ ListCol G D (residual G R D c) := by
  intro g
  obtain ⟨f,a,k⟩ := restore hc g
  exact d ((k x p.mx).symm.trans ((p.pin.2.2.2 _ a).trans (k y p.my)))

omit [Fintype V] in
theorem split (hc : FourOn G (R \ D) c) : ∃ f, FourOn G (R \ D) f ∧ f x ≠ f y := by
  by_cases d : c x = c y
  · obtain ⟨b,m,e⟩ := exists_mem_ne (show 1 < #(range 4) by decide) (c x)
    exact ⟨_,swapShore hc x (hc.bound x p.mx) (mem_range.mp m),
      by simpa only [ite_eq_left (show Reach G (R \ D) x x from .refl),ite_eq_right p.sep,
        Equiv.swap_apply_left,← d] using e⟩
  exact ⟨c,hc,d⟩

omit [Fintype V] in
theorem lock (m : i ∈ D) (a : u ∈ anchors G (R \ D) i) (b : v ∈ anchors G (R \ D) i)
    (l : Reach G (R \ D) x u) (r : Reach G (R \ D) y v)
    (hc : FourOn G (R \ D) c) : c u = c x := by
  have um := (mem_anchors.mp a).1
  have vm := (mem_anchors.mp b).1
  have far : ¬Reach G (R \ D) x v := fun k => p.sep (k.trans (Reach.symm r p.my))
  have ne : u ≠ v := by rintro rfl; exact far l
  have must {f} (g : FourOn G (R \ D) f) (same : f u = f v) : f x = f y :=
    Classical.byContradiction fun d => ne (p.piece.inj (p.blocked g d) m a b same)
  let f := fun j => if Reach G (R \ D) x j then Equiv.swap (c u) (c v) (c j) else c j
  have g : FourOn G (R \ D) f := swapShore hc x (hc.bound _ um) (hc.bound _ vm)
  have eq : f u = f v := by simp [f,l,far]
  have e := must g eq
  by_contra no
  have diff : f u ≠ f x := by
    simp only [f,ite_eq_left l,ite_eq_left (show Reach G (R \ D) x x from .refl)]
    exact (Equiv.swap ..).injective.ne no
  obtain ⟨k,n,o⟩ := exists_mem_notMem_of_card_lt_card
    ((card_pair diff).trans_lt (show 2 < #(range 4) by decide))
  simp only [mem_insert,mem_singleton,not_or] at o
  have bad := must (swapShore g x (g.bound _ p.mx) (mem_range.mp n))
    (by rw [ite_eq_left l,ite_eq_right far,Equiv.swap_apply_of_ne_of_ne diff (Ne.symm o.1),eq])
  rw [ite_eq_left (show Reach G (R \ D) x x from .refl),ite_eq_right p.sep,Equiv.swap_apply_left,← e] at bad
  exact o.2 bad
end Shore
end BK9.V3.Agreement
