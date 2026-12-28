import AgreementWeight

/-! In a separated pair, each piece must sometimes block both orientations
of the same unequal choice. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest
open Reopen.Door.Clear.Tri.Signed
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {R S T D U : Finset V} {F : Finset (Finset V)} {x y z : V} {c : V → ℕ} {w : V → ℤ}

/-- Every single deletion at the first end admits a separating coloring. -/
def Breaks (G : SimpleGraph V) (R : Finset V) (x y : V) :=
  ∀ v ∈ R, G.Adj x v → ∃ c, FourOn G (R.erase v) c ∧ c x ≠ c y

omit [Fintype V] in
theorem Breaks.remove (br : Breaks G R x y) (sub : D ⊆ R) (hit : degIn G D x = 1) :
    ∃ c, FourOn G (R \ D) c ∧ c x ≠ c y := by
  obtain ⟨v,n,e⟩ := degIn_pos_iff.mp (show 0 < degIn G D x by omega)
  obtain ⟨c,h,d⟩ := br v (sub n) e
  have s : R \ D ⊆ R.erase v := fun i m =>
    mem_erase.mpr ⟨fun t => (mem_sdiff.mp m).2 (t.symm ▸ n),(mem_sdiff.mp m).1⟩
  exact ⟨c,h.restrict s (fun _ _ _ _ k => k),d⟩

namespace Bundle
variable (p : Bundle G R T F x y)
include p

omit [Fintype V] in
theorem reverseColors (hc : FourOn G (R \ T) c)
    (eq : Grid.free G (Common.off R T x y) c x = Grid.free G (Common.off R T x y) c y) :
    ∃ d, FourOn G (R \ T) d ∧ d x = c y ∧ d y = c x ∧
      ∀ i ∈ Common.off R T x y, d i = c i := by
  have free {i} (m : i ∈ R \ T) : c i ∈ Grid.free G (Common.off R T x y) c i := by
    refine mem_sdiff.mpr ⟨mem_range.mpr (hc.bound _ m),?_⟩
    intro f
    obtain ⟨j,k,e⟩ := mem_image.mp f
    obtain ⟨u,g⟩ := mem_anchors.mp k
    exact hc.valid i m j (mem_sdiff.mp u).1 g e.symm
  exact Grid.choices (hc.restrict (show Common.off R T x y ⊆ R \ T from sdiff_subset)
    (fun _ _ _ _ e => e)) p.sep p.miss (eq.symm ▸ free p.my) (eq ▸ free p.mx)

theorem reverseFail (dx : degIn G R x ≤ 4) (dy : degIn G R y ≤ 4)
    (a : ForcedPair G R x y) (zm : z ∈ Common.off R T x y) (pin : ForcedPair G R x z)
    (two : F = {D,U}) (ne : D ≠ U) (hc : FourOn G (R \ D) c) (diff : c x ≠ c y) :
    ∃ f, FourOn G (R \ T) f ∧ f x = c y ∧ f y = c x ∧
      (∀ i ∈ Common.off R T x y, f i = c i) ∧ ¬ ListCol G D (residual G R T f) := by
  have m : D ∈ F := two.symm ▸ mem_insert_self ..
  have n : U ∈ F := by simp [two]
  have sz : 2 ≤ F.card := by rw [two,card_pair ne]
  have dom : R \ T ⊆ R \ D := sdiff_subset_sdiff (Finset.Subset.refl _) (p.piece D m).inside
  have g := hc.restrict dom (fun _ _ _ _ e => e)
  have eq := p.palette dx dy sz a (g.restrict sdiff_subset (fun _ _ _ _ e => e))
  obtain ⟨f,v,l,r,keep⟩ := p.reverseColors g eq
  refine ⟨f,v,l,r,keep,fun col => ?_⟩
  obtain ⟨d,b,di,neq,same,k⟩ := p.diagonal m sz dx dy a hc diff zm
  have pair {t : V → ℕ} (cd : ListCol G D (residual G R T t))
      (cu : ListCol G U (residual G R T t)) (A) (i : A ∈ F) :
      ListCol G A (residual G R T t) := by
    rw [two,mem_insert,mem_singleton] at i
    rcases i with rfl|rfl
    · exact cd
    exact cu
  have bd : ¬ ListCol G U (residual G R T d) := by
    intro good
    obtain ⟨t,h,j⟩ := p.putBack b (pair k good)
    exact neq ((j _ p.mx).symm.trans ((pin.2.2.2 t h).trans (j _ (mem_sdiff.mp zm).1)))
  have bf : ¬ ListCol G U (residual G R T f) := by
    intro good
    obtain ⟨t,h,j⟩ := p.putBack v (pair col good)
    exact diff (by rw [← r,← l,← j _ p.mx,← j _ p.my,a.2.2.2 t h])
  have e := (p.piece U n).signal_eq p.mx p.my (p.first _ n) (p.second _ n)
    b v (fun i t => (same i t).trans (keep i t).symm) bd bf
  have u : c x ∈ signal (f x) (f y) := by simp [mem_signal,l,r,diff.symm]
  rw [← e,mem_signal,di] at u
  exact u Iff.rfl

theorem equalLoad (br : Breaks G R x y)
    (dx : degIn G R x ≤ 4) (dy : degIn G R y ≤ 4)
    (a : ForcedPair G R x y) (zm : z ∈ Common.off R T x y) (pin : ForcedPair G R x z)
    (two : F = {D,U}) (ne : D ≠ U) (bal : Balanced G w D) :
    load G D w x = load G D w y := by
  have m : D ∈ F := two.symm ▸ mem_insert_self ..
  have dom : R \ T ⊆ R \ D := sdiff_subset_sdiff (Finset.Subset.refl _) (p.piece D m).inside
  obtain ⟨c,hc,diff⟩ := br.remove ((p.piece D m).inside.trans p.sub) (p.first _ m)
  obtain ⟨f,_,l,r,keep,bad⟩ := p.reverseFail dx dy a zm pin two ne hc diff
  have eq := (p.piece D m).compare bal p.mx p.my p.sep keep bad (p.mustFail m a hc diff)
    (hc.bound _ (dom p.mx))
  simpa [l,r,Ne.symm diff] using eq.symm
end Bundle
end BK9.V3.Agreement
