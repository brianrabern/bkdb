import AgreementBundle

/-! Two or more separate low connections force identical exterior palettes. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {R T : Finset V} {F : Finset (Finset V)} {x y z : V} {c : V → ℕ}

/-- The pairs from a color outside B already consume all of the budget.
One pair not using that color breaks it. -/
theorem paletteSub {A B : Finset ℕ} {E : Finset (Finset ℕ)}
    (a2 : 1 < A.card) (b2 : 1 < B.card) (le : E.card ≤ B.card)
    (cover : ∀ a ∈ A, ∀ b ∈ B, a ≠ b → signal a b ∈ E) : A ⊆ B := by
  intro a m
  by_contra no
  have ne {b} (n : b ∈ B) : a ≠ b := fun e => no (e.symm ▸ n)
  have inc : B.image (signal a) ⊆ E := by
    intro u n
    obtain ⟨b,k,rfl⟩ := mem_image.mp n
    exact cover a m b k (ne k)
  have inj : Set.InjOn (signal a) ↑B := by
    intro b k d l eq
    have u : b ∈ signal a b := mem_signal.mpr (by have := ne k; tauto)
    rw [eq,mem_signal] at u
    have := ne k
    grind
  have eq := eq_of_subset_of_card_le inc (le.trans (card_image_of_injOn inj).ge)
  obtain ⟨u,k,d⟩ := exists_mem_ne a2 a
  obtain ⟨v,l,f⟩ := exists_mem_ne b2 u
  have hit := cover u k v l f.symm
  rw [← eq] at hit
  obtain ⟨w,n,g⟩ := mem_image.mp hit
  have h : a ∈ signal a w := mem_signal.mpr (by have := ne n; grind)
  rw [g,mem_signal] at h
  have := ne l
  grind

namespace Bundle
variable (p : Bundle G R T F x y)
include p

omit [Fintype V] in
theorem otherOptions (dy : degIn G R y ≤ 4) (c : V → ℕ) :
    F.card ≤ #(Grid.free G (Common.off R T x y) c y) := by
  simpa only [Common.off,Finset.pair_comm y x] using p.rev.options dy c

theorem palette (dx : degIn G R x ≤ 4) (dy : degIn G R y ≤ 4) (k : 2 ≤ F.card)
    (a : ForcedPair G R x y) (hc : FourOn G (Common.off R T x y) c) :
    Grid.free G (Common.off R T x y) c x = Grid.free G (Common.off R T x y) c y := by
  obtain ⟨E,small,ok⟩ := p.budget hc
  have cover (i) (m : i ∈ Grid.free G (Common.off R T x y) c x)
      (j) (n : j ∈ Grid.free G (Common.off R T x y) c y) (ne : i ≠ j) :
      signal i j ∈ E := by
    by_contra fresh
    obtain ⟨d,g,l,r,_⟩ := ok i m j n fresh
    exact ne (l.symm.trans ((a.2.2.2 d g).trans r))
  have u := p.options dx c
  have v := p.otherOptions dy c
  exact Subset.antisymm (paletteSub (k.trans u) (k.trans v) (small.trans v) cover)
    (paletteSub (k.trans v) (k.trans u) (small.trans u)
      (fun j n i m ne => signal_comm i j ▸ cover i m j n ne.symm))

theorem trace (dx : degIn G R x ≤ 4) (dy : degIn G R y ≤ 4) (k : 2 ≤ F.card)
    (a : ForcedPair G R x y) (hc : FourOn G (Common.off R T x y) c) :
    (anchors G (Common.off R T x y) x).image c =
      (anchors G (Common.off R T x y) y).image c := by
  have sub (i) : (anchors G (Common.off R T x y) i).image c ⊆ range 4 :=
    image_subset_iff.mpr fun _ m => mem_range.mpr (hc.bound _ (mem_anchors.mp m).1)
  have eq := p.palette dx dy k a hc
  unfold Grid.free at eq
  rw [← Finset.sdiff_sdiff_eq_self (sub x),eq,Finset.sdiff_sdiff_eq_self (sub y)]

omit [Fintype V] in
theorem degree (v : V) (one : ∀ D ∈ F, degIn G D v = 1) :
    degIn G T v = F.card := by
  have eq : anchors G T v = F.biUnion (fun D => anchors G D v) := by
    ext i
    constructor
    · intro m
      obtain ⟨k,e⟩ := mem_anchors.mp m
      obtain ⟨D,h,l⟩ := p.cover i k
      exact mem_biUnion.mpr ⟨D,h,mem_anchors.mpr ⟨l,e⟩⟩
    intro m
    obtain ⟨D,k,n⟩ := mem_biUnion.mp m
    obtain ⟨l,e⟩ := mem_anchors.mp n
    exact mem_anchors.mpr ⟨(p.piece D k).inside l,e⟩
  rw [degIn,eq,card_biUnion (by
    intro D h E k ne
    exact (p.dis h k ne).mono (filter_subset ..) (filter_subset ..)),
    sum_const_nat (show ∀ D ∈ F, #(anchors G D v) = 1 from one),mul_one]

end Bundle
end BK9.V3.Agreement
