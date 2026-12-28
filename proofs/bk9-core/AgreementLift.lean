import AgreementRoot

/-! Two connections between pinned highs leave no constraint on the
exterior. Every exterior coloring lifts, with a unique common color. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest
open Reopen.Door.Clear.Tri.Signed
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {R S T D U : Finset V} {F : Finset (Finset V)} {x y z : V} {c d f : V → ℕ}

namespace Bundle
variable (p : Bundle G R T F x y)
include p

omit [Fintype V] in
theorem reject (hc : FourOn G (R \ T) c) (a : ForcedPair G R x y) (diff : c x ≠ c y) :
    ∃ A ∈ F, ¬ ListCol G A (residual G R T c) := by
  by_contra! all
  obtain ⟨g,v,t⟩ := p.putBack hc all
  exact diff ((t _ p.mx).symm.trans ((a.2.2.2 g v).trans (t _ p.my)))

theorem distinct (m : D ∈ F) (hc : FourOn G (R \ T) c) (hd : FourOn G (R \ T) d)
    (eq : c x = c y) (ne : d x ≠ d y) (same : ∀ i ∈ Common.off R T x y, c i = d i)
    (bc : ¬ ListCol G D (residual G R T c)) (bd : ¬ ListCol G D (residual G R T d)) :
    False := by
  have e := (p.piece D m).signal_eq p.mx p.my (p.first _ m) (p.second _ m) hc hd same bc bd
  have k : d x ∈ signal (d x) (d y) := by simp [mem_signal,ne.symm]
  rw [← e,mem_signal,eq] at k
  exact k Iff.rfl

variable (br : Breaks G R x y)
    (dx : degIn G R x ≤ 4) (dy : degIn G R y ≤ 4)
    (a : ForcedPair G R x y) (zm : z ∈ Common.off R T x y) (pin : ForcedPair G R x z)
    (two : F.card = 2)
include br dx dy a zm pin two

theorem uniqueDiagonal (m : D ∈ F) (hc : FourOn G (R \ T) c)
    (eq : c x = c y) (eq' : d x = d y) (same : ∀ i ∈ Common.off R T x y, c i = d i)
    (bc : ¬ ListCol G D (residual G R T c)) (bd : ¬ ListCol G D (residual G R T d)) :
    c x = d x := by
  obtain ⟨U,n,k⟩ := exists_mem_ne (show 1 < F.card by omega) D
  have pair : F = {D,U} := (eq_of_subset_of_card_le
    (insert_subset m (singleton_subset_iff.mpr n)) (by rw [card_pair k.symm,two])).symm
  obtain ⟨w,b,l⟩ := unitLoad (p.piece _ m).cn (p.first _ m)
  have r := p.equalLoad br dx dy a zm pin pair k.symm b
  have t := (p.piece D m).compare b p.mx p.my p.sep same bc bd (hc.bound _ p.mx)
  by_contra ne
  simp [← eq,← eq',Ne.symm ne,← r,l] at t

theorem other (hc : FourOn G (Common.off R T x y) c)
    {u v : ℕ} (m : u ∈ Grid.free G (Common.off R T x y) c x)
    (n : v ∈ Grid.free G (Common.off R T x y) c x) (no : u ≠ c z) (diff : v ≠ u) :
    v = c z ∧
    ∃ g, FourOn G R g ∧ g x = c z ∧ g y = c z ∧ ∀ i ∈ Common.off R T x y, g i = c i := by
  have l := p.palette dx dy two.ge a hc
  obtain ⟨f,b,f₁,f₂,f₃⟩ := Grid.choices hc p.sep p.miss m (l ▸ m)
  obtain ⟨g,k,g₁,g₂,g₃⟩ := Grid.choices hc p.sep p.miss n (l ▸ m)
  obtain ⟨d,r,d₁,d₂,d₃⟩ := Grid.choices hc p.sep p.miss n (l ▸ n)
  have first : ∃ A ∈ F, ¬ ListCol G A (residual G R T f) := by
    by_contra! all
    obtain ⟨j,s,t⟩ := p.putBack b all
    exact no (f₁.symm.trans ((t _ p.mx).symm.trans ((pin.2.2.2 j s).trans
      ((t _ (mem_sdiff.mp zm).1).trans (f₃ _ zm)))))
  obtain ⟨A,ma,ba⟩ := first
  have neq : g x ≠ g y := by rwa [g₁,g₂]
  obtain ⟨B,mb,bb⟩ := p.reject k a neq
  have ab : A ≠ B := by
    rintro rfl
    exact p.distinct ma b k (f₁.trans f₂.symm) neq
      (fun i t => (f₃ i t).trans (g₃ i t).symm) ba bb
  have pair : F = {A,B} := (eq_of_subset_of_card_le
    (insert_subset ma (singleton_subset_iff.mpr mb)) (by rw [card_pair ab,two])).symm
  have all (P) (t : P ∈ F) : ListCol G P (residual G R T d) := by
    by_contra bad
    rw [pair,mem_insert,mem_singleton] at t
    rcases t with rfl|rfl
    · have eq := p.uniqueDiagonal br dx dy a zm pin two ma b (f₁.trans f₂.symm)
        (d₁.trans d₂.symm) (fun i t => (f₃ i t).trans (d₃ i t).symm) ba bad
      exact diff (d₁.symm.trans (eq.symm.trans f₁))
    exact p.distinct mb r k (d₁.trans d₂.symm) neq
      (fun i t => (d₃ i t).trans (g₃ i t).symm) bad bb
  obtain ⟨j,s,t⟩ := p.putBack r all
  have keep (i) (m : i ∈ Common.off R T x y) := (t _ (mem_sdiff.mp m).1).trans (d₃ i m)
  have e := (pin.2.2.2 j s).trans (keep z zm)
  exact ⟨d₁.symm.trans ((t _ p.mx).symm.trans e),j,s,e,(a.2.2.2 j s).symm.trans e,keep⟩

theorem lift (hc : FourOn G (Common.off R T x y) c) :
    ∃ g, FourOn G R g ∧ g x = c z ∧ g y = c z ∧ ∀ i ∈ Common.off R T x y, g i = c i := by
  have size := two.ge.trans (p.options dx c)
  obtain ⟨u,m,no⟩ := exists_mem_ne size (c z)
  obtain ⟨v,n,diff⟩ := exists_mem_ne size u
  exact (p.other br dx dy a zm pin two hc m n no diff).2

theorem oneOf (hc : FourOn G (R \ T) c) (diff : c x ≠ c y) :
    c x = c z ∨ c y = c z := by
  have g : FourOn G (Common.off R T x y) c := hc.restrict sdiff_subset (fun _ _ _ _ e => e)
  have free {i} (m : i ∈ R \ T) : c i ∈ Grid.free G (Common.off R T x y) c i := by
    refine mem_sdiff.mpr ⟨mem_range.mpr (hc.bound _ m),?_⟩
    intro f
    obtain ⟨j,k,e⟩ := mem_image.mp f
    obtain ⟨u,r⟩ := mem_anchors.mp k
    exact hc.valid i m j (mem_sdiff.mp u).1 r e.symm
  by_cases eq : c x = c z
  · exact .inl eq
  have l := p.palette dx dy two.ge a g
  exact .inr (p.other br dx dy a zm pin two g (free p.mx)
    (l.symm ▸ free p.my) eq diff.symm).1
end Bundle
end BK9.V3.Agreement
