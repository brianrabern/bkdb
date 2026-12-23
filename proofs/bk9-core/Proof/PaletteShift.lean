import PaletteCounts
import TwoAddition

/-! # IX §4. Renaming the colours on one side of a cut -/

namespace BK9.V3.Static.Palette
open Finset SimpleGraph

theorem fixed {B : Finset Cell} {a : Colour} (same : ∀ σ ∈ allowed B, σ a = a) :
    (allowed B).card ≤ 6 := by
  have sub : allowed B ⊆ hit (a,a) := fun σ h => mem_hit.mpr (same σ h)
  exact (card_le_card sub).trans (hit_card _).le

theorem fixed_pair {B : Finset Cell} {a b : Colour} (ne : a ≠ b)
    (same : ∀ σ ∈ allowed B, σ a = a ∧ σ b = b) : (allowed B).card ≤ 2 := by
  have sub : allowed B ⊆ hit (a,a) ∩ hit (b,b) :=
    fun σ h => mem_inter.mpr ⟨mem_hit.mpr (same σ h).1,mem_hit.mpr (same σ h).2⟩
  exact (card_le_card sub).trans (overlap (a,a) (b,b) ⟨ne,ne⟩).le

theorem preserved_pair {B : Finset Cell} {a b : Colour} (ne : a ≠ b)
    (same : ∀ σ ∈ allowed B, (σ a = a ∧ σ b = b) ∨ (σ a = b ∧ σ b = a)) :
    (allowed B).card ≤ 4 := by
  have sub : allowed B ⊆ (hit (a,a) ∩ hit (b,b)) ∪ (hit (a,b) ∩ hit (b,a)) := by
    intro σ h
    simp only [mem_union,mem_inter,mem_hit]
    exact same σ h
  have le := (card_le_card sub).trans (card_union_le ..)
  rw [overlap (a,a) (b,b) ⟨ne,ne⟩,overlap (a,b) (b,a) ⟨ne,ne.symm⟩] at le
  exact le

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {X T R : Finset V} {c : V → ℕ} {v w : V}

def ink (c : V → ℕ) (v : V) : Colour := ⟨c v % 4,Nat.mod_lt _ (by decide)⟩

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem ink_val (col : FourOn G R c) (hv : v ∈ R) : (ink c v).val = c v :=
  Nat.mod_eq_of_lt (col.bound _ hv)

def cells (G : SimpleGraph V) [DecidableRel G.Adj] (X T : Finset V) (c : V → ℕ) :=
  (T.sigma (anchors G X)).image (fun p => (ink c p.1,ink c p.2))

def shift (T : Finset V) (σ : Renaming) (c : V → ℕ) (v : V) :=
  if v ∈ T then (σ (ink c v)).val else c v

omit [DecidableEq V] in
theorem survivors (col : FourOn G R c) (sx : X ⊆ R) (st : T ⊆ R) :
    24 ≤ (allowed (cells G X T c)).card + crossing G X T * 6 ∧
    (crossing G X T ≤ 4 → 4 ≤ (allowed (cells G X T c)).card) := by
  have le : (cells G X T c).card ≤ crossing G X T := by
    unfold cells
    exact card_image_le.trans (by rw [card_sigma];exact le_rfl)
  have off (a) (ha : a ∈ cells G X T c) : a.1 ≠ a.2 := by
    obtain ⟨⟨v,w⟩,h,rfl⟩ := mem_image.mp ha
    obtain ⟨vt,k⟩ := mem_sigma.mp h
    obtain ⟨wx,e⟩ := mem_anchors.mp k
    change ink c v ≠ ink c w
    intro eq
    exact col.valid v (st vt) w (sx wx) e ((ink_val col (st vt)).symm.trans
      ((congrArg Fin.val eq).trans (ink_val col (sx wx))))
  have := allowed_simple (cells G X T c)
  refine ⟨by omega,fun small => ?_⟩
  by_cases four : (cells G X T c).card = 4
  · exact allowed_four off four
  · omega

theorem shifted (col : FourOn G R c) (sx : X ⊆ R) {σ : Renaming}
    (good : σ ∈ allowed (cells G X (R \ X) c)) : FourOn G R (shift (R \ X) σ c) := by
  have split {v w} (vt : v ∈ R \ X) (wx : w ∈ X) (e : G.Adj v w) :
      (σ (ink c v)).val ≠ c w := by
    have link : (ink c v,ink c w) ∈ cells G X (R \ X) c := mem_image.mpr
      ⟨⟨v,w⟩,mem_sigma.mpr ⟨vt,mem_anchors.mpr ⟨wx,e⟩⟩,rfl⟩
    exact fun eq => mem_allowed.mp good _ link (Fin.ext (eq.trans (ink_val col (sx wx)).symm))
  constructor
  · intro v hv
    unfold shift
    split
    · exact (σ (ink c v)).isLt
    · exact col.bound _ hv
  · intro u hu v hv e
    have factor (w) (hw : w ∈ R) (no : w ∉ R \ X) : w ∈ X :=
      by_contra (fun k => no (mem_sdiff.mpr ⟨hw,k⟩))
    unfold shift
    split_ifs with ut vt vt
    · intro eq
      have k := σ.injective (Fin.ext eq)
      exact col.valid _ hu _ hv e ((ink_val col hu).symm.trans
        ((congrArg Fin.val k).trans (ink_val col hv)))
    · exact split ut (factor v hv vt) e
    · exact (split vt (factor u hu ut) e.symm).symm
    · exact col.valid _ hu _ hv e

theorem shift_x (σ : Renaming) (hx : v ∈ X) :
    shift (R \ X) σ c v = c v := ite_eq_right (fun k => (mem_sdiff.mp k).2 hx)

theorem shift_t (σ : Renaming) (ht : v ∈ T) :
    shift T σ c v = (σ (ink c v)).val := ite_eq_left ht

end BK9.V3.Static.Palette
