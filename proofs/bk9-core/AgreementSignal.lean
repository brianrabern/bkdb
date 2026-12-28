import AgreementComponent

/-! A blocked connected piece cannot change a color at a single contact. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {R T D : Finset V} {x y i : V} {c d : V → ℕ}

structure Piece (G : SimpleGraph V) [DecidableRel G.Adj] (R T D : Finset V) : Prop where
  sub : T ⊆ R
  inside : D ⊆ T
  cn : ConnOn G D
  closed : ∀ i ∈ D, ∀ j ∈ T, G.Adj i j → j ∈ D
  low : ∀ i ∈ D, degIn G R i ≤ 4

namespace Piece
variable (p : Piece G R T D)
include p

omit [Fintype V] in
theorem room (c : V → ℕ) {i} (m : i ∈ D) :
    degIn G D i ≤ #(residual G R T c i) := by
  apply (degIn_mono p.inside i).trans
  exact card_left p.sub c ((p.low _ m).trans (card_range 4).ge)

omit [Fintype V] in
theorem inj (bad : ¬ ListCol G D (residual G R T c)) (m : i ∈ D) :
    Set.InjOn c ↑(anchors G (R \ T) i) := by
  by_contra no
  have lt : #((anchors G (R \ T) i).image c) < degIn G (R \ T) i :=
    lt_of_le_of_ne card_image_le (fun e => no (card_image_iff.mp e))
  have k : #(range 4) - #((anchors G (R \ T) i).image c) ≤ #(residual G R T c i) :=
    le_card_sdiff ..
  have sum := degIn_union (G := G) (disjoint_sdiff (s := T) (t := R)) i
  rw [union_sdiff_of_subset p.sub] at sum
  rw [card_range] at k
  apply bad (listCol_of_surplus p.cn (fun _ n => p.room c n) m ?_)
  have := p.low i m
  have := degIn_mono (G := G) p.inside i
  omega

/-- If membership of color k changes only at the exterior vertex x,
and x has one edge in the piece, one coloring extends there. -/
theorem single (mx : x ∈ R \ T) (dx : degIn G D x = 1) (k : ℕ) (bound : k < 4)
    (hit : c x = k) (miss : d x ≠ k)
    (same : ∀ i ∈ R \ T, i ≠ x → (c i = k ↔ d i = k))
    (bc : ¬ ListCol G D (residual G R T c)) (bd : ¬ ListCol G D (residual G R T d)) :
    False := by
  have cnt : Column.count D (residual G R T c) (residual G R T d) k = 1 := by
    rw [← dx,Column.count,degIn,anchors,card_filter]
    apply sum_congr rfl
    intro i m
    by_cases e : G.Adj x i
    · have a : x ∈ anchors G (R \ T) i := mem_anchors.mpr ⟨mx,e.symm⟩
      have o : k ∉ residual G R T c i := fun g =>
        (mem_sdiff.mp g).2 (mem_image.mpr ⟨x,a,hit⟩)
      have u : k ∈ residual G R T d i := by
        refine mem_sdiff.mpr ⟨mem_range.mpr bound,fun g => ?_⟩
        obtain ⟨j,l,r⟩ := mem_image.mp g
        have ne : j ≠ x := by rintro rfl; exact miss r
        exact ne (p.inj bc m l a (((same j (mem_anchors.mp l).1 ne).mpr r).trans hit.symm))
      simp [Column.bit,e,o,u]
    have eq : k ∈ (anchors G (R \ T) i).image c ↔ k ∈ (anchors G (R \ T) i).image d := by
      simp only [mem_image]
      apply exists_congr
      intro j
      apply and_congr_right
      intro l
      exact same j (mem_anchors.mp l).1 (by rintro rfl; exact e (mem_anchors.mp l).2.symm)
    simp [Column.bit,e,residual,left,eq]
  have a : Column.Stuck G D (residual G R T c) := ⟨fun _ n => p.room c n,bc⟩
  have b : Column.Stuck G D (residual G R T d) := ⟨fun _ n => p.room d n,bd⟩
  exact (by decide : (1 : ℕ) ≠ 3) (cnt.symm.trans (Column.sharp a b p.cn k (.inl cnt)).1)

end Piece

/-- The two boundary colors with odd multiplicity. -/
def signal (a b : ℕ) : Finset ℕ := if a = b then ∅ else {a,b}

theorem signal_comm (a b : ℕ) : signal a b = signal b a := by
  ext; simp [signal]; split_ifs <;> grind

theorem mem_signal {a b k : ℕ} :
    k ∈ signal a b ↔ ¬ (a = k ↔ b = k) := by
  simp [signal]; split_ifs <;> grind

theorem Piece.signal_eq (p : Piece G R T D) (mx : x ∈ R \ T) (my : y ∈ R \ T)
    (dx : degIn G D x = 1) (dy : degIn G D y = 1)
    (hc : FourOn G (R \ T) c) (hd : FourOn G (R \ T) d)
    (same : ∀ i ∈ Common.off R T x y, c i = d i)
    (bc : ¬ ListCol G D (residual G R T c)) (bd : ¬ ListCol G D (residual G R T d)) :
    signal (c x) (c y) = signal (d x) (d y) := by
  ext k
  rw [mem_signal,mem_signal]
  have step {i j} (mi : i ∈ R \ T) (di : degIn G D i = 1)
      (perm : (i = x ∧ j = y) ∨ (i = y ∧ j = x)) (e : c j = k ↔ d j = k) :
      c i = k ↔ d i = k := by
    have keep (w) (m : w ∈ R \ T) (n : w ≠ i) : c w = k ↔ d w = k := by
      by_cases a : w = j
      · exact a.symm ▸ e
      rw [same w (mem_sdiff.mpr ⟨m,by simp only [mem_insert,mem_singleton]; grind⟩)]
    constructor
    · intro a
      by_contra b
      exact p.single mi di k (a ▸ hc.bound i mi) a b keep bc bd
    intro a
    by_contra b
    exact p.single mi di k (a ▸ hd.bound i mi) a b (fun w m n => (keep w m n).symm) bd bc
  have l := step (j := y) mx dx (.inl ⟨rfl,rfl⟩)
  have r := step (j := x) my dy (.inr ⟨rfl,rfl⟩)
  tauto

end BK9.V3.Agreement
