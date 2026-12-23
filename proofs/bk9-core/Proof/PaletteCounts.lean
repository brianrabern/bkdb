import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

/-! # IX §4. Permutations of four colours -/

namespace BK9.V3.Static.Palette
open Finset Equiv
abbrev Colour := Fin 4
abbrev Renaming := Perm Colour
abbrev Cell := Colour × Colour

def hit (a : Cell) : Finset Renaming := univ.filter fun σ => σ a.1 = a.2

def Compatible (a b : Cell) := a.1 ≠ b.1 ∧ a.2 ≠ b.2

def allowed (B : Finset Cell) : Finset Renaming := univ.filter fun σ => ∀ a ∈ B, σ a.1 ≠ a.2

theorem mem_hit {σ : Renaming} {a : Cell} : σ ∈ hit a ↔ σ a.1 = a.2 := by simp [hit]

theorem mem_allowed {σ : Renaming} {B : Finset Cell} :
    σ ∈ allowed B ↔ ∀ a ∈ B, σ a.1 ≠ a.2 := by simp [allowed]

theorem total : (univ : Finset Renaming).card = 24 := by
  rw [card_univ,Fintype.card_perm,Fintype.card_fin]
  decide

theorem hit_card (a : Cell) : (hit a).card = 6 := by
  have same (j : Colour) (_ : j ∈ univ) :
      (univ.filter fun σ : Renaming => σ a.1 = j).card = (hit a).card := by
    apply card_equiv (Equiv.mulLeft (swap j a.2))
    intro σ
    rw [mem_hit,mem_filter]
    change (_ ∧ _) ↔ (swap j a.2) (σ a.1) = a.2
    simp only [mem_univ,true_and]
    exact (swap j a.2).injective.eq_iff.symm.trans (by rw [swap_apply_left])
  have count := sum_card_fiberwise_eq_card_filter (univ : Finset Renaming)
    (univ : Finset Colour) (fun σ => σ a.1)
  rw [sum_const_nat same,card_univ,Fintype.card_fin,filter_true_of_mem (fun _ _ => mem_univ _),
    total] at count
  omega

theorem overlap (a b : Cell) (ok : Compatible a b) : (hit a ∩ hit b).card = 2 := by
  have same (j : Colour) (hj : j ∈ univ.erase a.2) :
      ((hit a).filter fun σ : Renaming => σ b.1 = j).card = (hit a ∩ hit b).card := by
    have ja := (mem_erase.mp hj).1
    let f := swap j b.2
    have fa : f a.2 = a.2 := by simp [f,swap_apply_def,ja.symm,ok.2]
    have fj : f j = b.2 := swap_apply_left ..
    apply card_equiv (Equiv.mulLeft f)
    intro σ
    rw [mem_filter,mem_hit,mem_inter,mem_hit,mem_hit]
    change _ ↔ f (σ a.1) = a.2 ∧ f (σ b.1) = b.2
    exact and_congr (f.injective.eq_iff.symm.trans (by rw [fa]))
      (f.injective.eq_iff.symm.trans (by rw [fj]))
  have count := sum_card_fiberwise_eq_card_filter (hit a) (univ.erase a.2)
    (fun σ => σ b.1)
  have all (σ : Renaming) (hσ : σ ∈ hit a) : σ b.1 ∈ univ.erase a.2 :=
    mem_erase.mpr ⟨fun e => ok.1 (σ.injective ((mem_hit.mp hσ).trans e.symm)),mem_univ _⟩
  rw [sum_const_nat same,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,
    filter_true_of_mem all,hit_card] at count
  omega

theorem compatible_pair {B : Finset Cell} (off : ∀ a ∈ B, a.1 ≠ a.2) (size : B.card = 4) :
    ∃ a ∈ B, ∃ b ∈ B, Compatible a b := by
  by_contra! none
  obtain ⟨a,ha⟩ := card_pos.mp (show B.card > 0 by omega)
  have line : (∀ u ∈ B, u.1 = a.1) ∨ (∀ u ∈ B, u.2 = a.2) := by
    by_contra! no
    obtain ⟨⟨u,hu,nu⟩,v,hv,nv⟩ := no
    have no1 := none u hu a ha
    have no2 := none v hv a ha
    have no3 := none u hu v hv
    unfold Compatible at no1 no2 no3
    grind
  have n (s : Colour) : (univ.erase s).card = 3 := by
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  rcases line with l | l
  · have sub : B.image Prod.snd ⊆ univ.erase a.1 := by
      apply image_subset_iff.mpr
      intro u hu
      exact mem_erase.mpr ⟨fun e => off u hu ((l u hu).trans e.symm),mem_univ _⟩
    have inj : Set.InjOn Prod.snd ↑B := fun u hu v hv h => Prod.ext ((l u hu).trans (l v hv).symm) h
    have h := card_le_card sub
    rw [card_image_of_injOn inj,n,size] at h
    omega
  · have sub : B.image Prod.fst ⊆ univ.erase a.2 := by
      apply image_subset_iff.mpr
      intro u hu
      exact mem_erase.mpr ⟨fun e => off u hu (e.trans (l u hu).symm),mem_univ _⟩
    have inj : Set.InjOn Prod.fst ↑B := fun u hu v hv h => Prod.ext h ((l u hu).trans (l v hv).symm)
    have h := card_le_card sub
    rw [card_image_of_injOn inj,n,size] at h
    omega

/-- Four different cells off the diagonal contain two compatible pairs.
The second pair can be chosen to use a cell outside the first. -/
theorem two_pairs {B : Finset Cell} (off : ∀ a ∈ B, a.1 ≠ a.2) (size : B.card = 4) :
    ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      Compatible a b ∧ Compatible c d ∧ c ≠ a ∧ c ≠ b := by
  obtain ⟨a,ha,b,hb,ok⟩ := compatible_pair off size
  have ne : a ≠ b := fun e => ok.1 (congrArg Prod.fst e)
  have sub : ({a,b} : Finset Cell) ⊆ B := insert_subset ha (singleton_subset_iff.mpr hb)
  have left : (B \ {a,b}).card = 2 := by rw [card_sdiff_of_subset sub,size,card_pair ne]
  obtain ⟨u,v,uv,h⟩ := card_eq_two.mp left
  have hu : u ∈ B \ {a,b} := by simp [h]
  have hv : v ∈ B \ {a,b} := by simp [h]
  simp only [mem_sdiff,mem_insert,mem_singleton,not_or] at hu hv
  refine ⟨a,ha,b,hb,?_⟩
  by_contra no
  have fail (c) (hc : c ∈ B) (ca : c ≠ a) (cb : c ≠ b) (d) (hd : d ∈ B) : ¬ Compatible c d :=
    fun k => no ⟨c,hc,d,hd,ok,k,ca,cb⟩
  have a1 := fail u hu.1 hu.2.1 hu.2.2 a ha
  have b1 := fail u hu.1 hu.2.1 hu.2.2 b hb
  have a2 := fail v hv.1 hv.2.1 hv.2.2 a ha
  have b2 := fail v hv.1 hv.2.1 hv.2.2 b hb
  have c := fail u hu.1 hu.2.1 hu.2.2 v hv.1
  unfold Compatible at a1 b1 a2 b2 c ok
  apply uv
  apply Prod.ext <;> grind

def bad (B : Finset Cell) (σ : Renaming) := B.filter (fun a => σ ∈ hit a)

theorem total_bad (B : Finset Cell) : ∑ σ : Renaming, (bad B σ).card = B.card * 6 := by
  simp only [bad,card_filter]
  rw [sum_comm]
  apply sum_const_nat
  intro a _
  rw [← card_filter]
  have eq : (univ.filter fun σ : Renaming => σ ∈ hit a) = hit a := by ext; simp
  rw [eq,hit_card]

theorem count_subset (A : Finset Renaming) :
    ∑ σ : Renaming, (if σ ∈ A then 1 else 0 : ℕ) = A.card := by
  rw [← card_filter,show (univ.filter fun σ : Renaming => σ ∈ A) = A by ext;simp]

theorem covers (B : Finset Cell) (σ : Renaming) :
    1 ≤ (if σ ∈ allowed B then 1 else 0) + (bad B σ).card := by
  split
  · omega
  · rename_i h
    rw [mem_allowed] at h
    push Not at h
    obtain ⟨a,ha,e⟩ := h
    have pos := card_pos.mpr (show (bad B σ).Nonempty from ⟨a,mem_filter.mpr ⟨ha,mem_hit.mpr e⟩⟩)
    omega

theorem allowed_simple (B : Finset Cell) : 24 ≤ (allowed B).card + B.card * 6 := by
  have le := sum_le_sum (s := univ) (fun σ _ => covers B σ)
  rw [sum_const,smul_eq_mul,total,sum_add_distrib,count_subset,total_bad] at le
  exact le

/-- Count two units of overlap independently. A permutation contributing to
both belongs to at least three forbidden cells, so both savings apply. -/
theorem allowed_four {B : Finset Cell} (off : ∀ a ∈ B, a.1 ≠ a.2) (size : B.card = 4) :
    4 ≤ (allowed B).card := by
  obtain ⟨a,ha,b,hb,c,hc,d,hd,ok,good,ca,cb⟩ := two_pairs off size
  have ne : a ≠ b := fun e => ok.1 (congrArg Prod.fst e)
  have cd : c ≠ d := fun e => good.1 (congrArg Prod.fst e)
  have step (σ : Renaming) (_ : σ ∈ univ) :
      1 + (if σ ∈ hit a ∩ hit b then 1 else 0) + (if σ ∈ hit c ∩ hit d then 1 else 0) ≤
        (if σ ∈ allowed B then 1 else 0) + (bad B σ).card := by
    have pair {u v} (hu : u ∈ B) (hv : v ∈ B) (h : σ ∈ hit u ∩ hit v) :
        ({u,v} : Finset Cell) ⊆ bad B σ :=
      insert_subset (mem_filter.mpr ⟨hu,(mem_inter.mp h).1⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨hv,(mem_inter.mp h).2⟩))
    by_cases ab : σ ∈ hit a ∩ hit b
    · by_cases xy : σ ∈ hit c ∩ hit d
      · have le := card_le_card (insert_subset
          (mem_filter.mpr ⟨hc,(mem_inter.mp xy).1⟩) (pair ha hb ab))
        rw [card_insert_of_notMem (by simp [ca,cb]),card_pair ne] at le
        change 2 + 1 ≤ (bad B σ).card at le
        split_ifs <;> omega
      · have le := card_le_card (pair ha hb ab)
        rw [card_pair ne] at le
        split_ifs <;> omega
    · by_cases xy : σ ∈ hit c ∩ hit d
      · have le := card_le_card (pair hc hd xy)
        rw [card_pair cd] at le
        split_ifs <;> omega
      · simpa only [ab,xy,↓reduceIte,add_zero] using covers B σ
  have le := sum_le_sum step
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,total,sum_add_distrib,
    count_subset,count_subset,count_subset,total_bad,overlap a b ok,overlap c d good,size] at le
  omega

end BK9.V3.Static.Palette
