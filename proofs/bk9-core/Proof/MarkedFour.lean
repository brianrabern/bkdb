import MarkedLayout

/-! # Splitting one row of the old low four -/

namespace BK9.V3
open Finset SimpleGraph HighLabels
variable {V : Type*} [DecidableEq V] {J K : SimpleGraph V} [DecidableRel K.Adj]
    {S R U : Finset V} {P : Finset (Finset V)}
    {t : V → Finset V} {m : V → V} {i x z a b c u : V}

namespace LowTriangle
variable (d : LowTriangle K R U x z) (h : CriticalOn K R)
    (cap : ∀ v ∈ R, degIn K R v ≤ 5) (size : R.card = 9)
    (il : i ∈ rest R U x z) (xi : K.Adj x i)
include d h il xi

theorem neighbor_in_four (ur : u ∈ R) (iu : K.Adj i u) (ux : u ≠ x) :
    u ∈ (rest R U x z).erase i := by
  have iz := (d.reverse_join h).separate _ il xi
  refine mem_erase.mpr ⟨iu.ne.symm,mem_sdiff.mpr ⟨ur,?_⟩⟩
  simp only [mem_insert,not_or]
  refine ⟨ux,fun eq => iz (eq ▸ iu.symm),?_⟩
  intro ut
  have hit : i ∈ anchors K R u := mem_anchors.mpr ⟨(mem_sdiff.mp il).1,iu.symm⟩
  rw [d.neighbors ut] at hit
  exact (mem_sdiff.mp il).2 (mem_erase.mp hit).2

include cap size

theorem remaining_rows (eq : (rest R U x z).erase i = {a,b,c}) (ab : a ≠ b)
    (ac : a ≠ c) (bc : b ≠ c) :
    (K.Adj x c ∧ K.Adj z a ∧ K.Adj z b) ∨
    (K.Adj x a ∧ K.Adj z b ∧ K.Adj z c) ∨
    (K.Adj x b ∧ K.Adj z c ∧ K.Adj z a) := by
  classical
  obtain ⟨_,_,two,_⟩ := d.degrees h (cap _ d.hx) (cap _ d.hy)
  let A := anchors K (rest R U x z) x
  have im : i ∈ A := mem_anchors.mpr ⟨il,xi⟩
  obtain ⟨w,aw⟩ := card_eq_one.mp (show (A.erase i).card = 1 by
    rw [card_erase_of_mem im,show A.card = 2 from two])
  obtain ⟨wi,wm⟩ := mem_erase.mp (show w ∈ A.erase i by rw [aw]; simp)
  obtain ⟨wl,xw⟩ := mem_anchors.mp wm
  have other {y} (ym : y ∈ ({a,b,c} : Finset V)) (yw : y ≠ w) : K.Adj z y := by
    obtain ⟨yi,yl⟩ := mem_erase.mp (eq.symm ▸ ym : y ∈ (rest R U x z).erase i)
    rcases (d.low_four h size).2.2 _ yl with e | e
    · have hit : y ∈ A.erase i := mem_erase.mpr ⟨yi,mem_anchors.mpr ⟨yl,e.1⟩⟩
      rw [aw,mem_singleton] at hit
      exact (yw hit).elim
    · exact e.1
  have row := (mem_erase.mpr ⟨wi,wl⟩ : w ∈ (rest R U x z).erase i)
  rw [eq,mem_insert,mem_insert,mem_singleton] at row
  rcases row with rfl | rfl | rfl
  · exact .inr (.inl ⟨xw,other (by simp) ab.symm,other (by simp) ac.symm⟩)
  · exact .inr (.inr ⟨xw,other (by simp) bc.symm,other (by simp) ab⟩)
  · exact .inl ⟨xw,other (by simp) ac,other (by simp) bc⟩
end LowTriangle
end BK9.V3
