import Mathlib

/-!
# Four extensions on average

Count independent transversals as sets. Deleting a specified representative
is injective on the transversals containing it. Thus if adding any part
multiplies the count by four, each vertex occurs in at most a quarter of
the choices. This proves the same growth bound at the next step.

The extension count follows the idea in Wang, §2.1 (arXiv:2612.33470).
-/

namespace BK9.Transversal

open Finset
variable {α ι : Type} [DecidableEq α] [DecidableEq ι]
    (R : α → α → Prop) (part : α → ι) (S : Finset α)

private noncomputable def choices (I : Finset ι) : Finset (Finset α) := by
  classical
  exact S.powerset.filter fun T =>
    (∀ x ∈ T, part x ∈ I) ∧ (∀ i ∈ I, ∃ x ∈ T, part x = i) ∧
    (∀ x ∈ T, ∀ y ∈ T, part x = part y → x = y) ∧
    (∀ x ∈ T, ∀ y ∈ T, ¬ R x y)

private theorem mem_choices {I : Finset ι} {T : Finset α} :
    T ∈ choices R part S I ↔ T ⊆ S ∧
      (∀ x ∈ T, part x ∈ I) ∧ (∀ i ∈ I, ∃ x ∈ T, part x = i) ∧
      (∀ x ∈ T, ∀ y ∈ T, part x = part y → x = y) ∧
      (∀ x ∈ T, ∀ y ∈ T, ¬ R x y) := by
  classical
  simp only [choices, mem_filter, mem_powerset]

private theorem erase_bound (I : Finset ι) (y : α) :
    ((choices R part S I).filter (y ∈ ·)).card ≤
      (choices R part S (I.erase (part y))).card := by
  apply card_le_card_of_injOn (fun T => T.erase y)
  · intro T hT
    obtain ⟨ht,hy⟩ := mem_filter.mp hT
    obtain ⟨sub,inside,hit,uniq,ind⟩ := (mem_choices R part S).mp ht
    apply (mem_choices R part S).mpr
    refine ⟨(erase_subset ..).trans sub, ?_, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨ne,hx⟩ := mem_erase.mp hx
      exact mem_erase.mpr ⟨fun e => ne (uniq x hx y hy e), inside x hx⟩
    · intro j hj
      obtain ⟨ne,hj⟩ := mem_erase.mp hj
      obtain ⟨x,hx,rfl⟩ := hit j hj
      exact ⟨x, mem_erase.mpr ⟨fun e => ne (congrArg part e),hx⟩, rfl⟩
    · exact fun x hx z hz => uniq x (mem_of_mem_erase hx) z (mem_of_mem_erase hz)
    · exact fun x hx z hz => ind x (mem_of_mem_erase hx) z (mem_of_mem_erase hz)
  · intro T ht U hu eq
    simpa only [insert_erase (mem_filter.mp ht).2, insert_erase (mem_filter.mp hu).2]
      using congrArg (insert y) eq

variable [Fintype α]

private theorem growth (hs : ∀ u v, R u v → R v u) (hi : ∀ u, ¬ R u u)
    (hdeg : ∀ u : α, ∀ T : Finset α, (∀ v ∈ T, R u v) → T.card ≤ 2)
    (I : Finset ι) (big : ∀ i ∈ I, 8 ≤ (S.filter (fun x => part x = i)).card) :
    ∀ i ∈ I, 4 * (choices R part S (I.erase i)).card ≤ (choices R part S I).card := by
  classical
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    intro i hiI
    let J := I.erase i
    let old := choices R part S J
    let A := S.filter (fun x => part x = i)
    let bad (x : α) := (univ.filter (R x)).biUnion fun y => old.filter (y ∈ ·)
    let good (x : α) := old \ bad x
    have rare (y : α) : (old.filter (y ∈ ·)).card ≤ old.card / 4 := by
      by_cases hy : part y ∈ J
      · have h := ih J (erase_ssubset hiI) (fun j hj => big j (mem_of_mem_erase hj)) _ hy
        exact (erase_bound R part S J y).trans (by change 4 * _ ≤ old.card at h; omega)
      · have e : old.filter (y ∈ ·) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro T ht
          obtain ⟨t,h⟩ := mem_filter.mp ht
          exact hy (((mem_choices R part S).mp t).2.1 _ h)
        simp [e]
    have half (x : α) : old.card ≤ 2 * (good x).card := by
      have b : (bad x).card ≤ 2 * (old.card / 4) :=
        (card_biUnion_le_card_mul _ _ _ (fun y _ => rare y)).trans
          (Nat.mul_le_mul_right _ (hdeg x _ fun _ h => (mem_filter.mp h).2))
      have c := card_le_card_sdiff_add_card (s := old) (t := bad x)
      unfold good
      omega
    have count : (A.sigma good).card ≤ (choices R part S I).card := by
      apply card_le_card_of_injOn (fun p => insert p.1 p.2)
      · rintro ⟨x,T⟩ hp
        obtain ⟨hx,ht⟩ := mem_sigma.mp hp
        obtain ⟨sx,px⟩ := mem_filter.mp hx
        obtain ⟨ht,ok⟩ := mem_sdiff.mp ht
        obtain ⟨sub,inside,hit,uniq,ind⟩ := (mem_choices R part S).mp ht
        have clean (y) (hy : y ∈ T) : ¬ R x y := fun e =>
          ok (mem_biUnion.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,e⟩,mem_filter.mpr ⟨ht,hy⟩⟩)
        apply (mem_choices R part S).mpr
        simp only [J, mem_erase] at inside hit
        refine ⟨insert_subset sx sub, ?_, ?_, ?_, ?_⟩
        · grind
        · intro j hj
          by_cases h : j = i
          · exact ⟨x,mem_insert_self ..,px.trans h.symm⟩
          obtain ⟨y,hy,e⟩ := hit j ⟨h,hj⟩
          exact ⟨y,mem_insert_of_mem hy,e⟩
        · grind
        · grind
      · rintro ⟨x,T⟩ ht ⟨y,U⟩ hu eq
        obtain ⟨hx,t⟩ := mem_sigma.mp ht
        obtain ⟨hy,u⟩ := mem_sigma.mp hu
        have outside {z : α} {W : Finset α} (hz : z ∈ A) (hw : W ∈ old) : z ∉ W :=
          fun h => (mem_erase.mp (((mem_choices R part S).mp hw).2.1 z h)).1 (mem_filter.mp hz).2
        change insert x T = insert y U at eq
        have t' := (mem_sdiff.mp t).1
        have u' := (mem_sdiff.mp u).1
        have xy := (mem_insert.mp (eq ▸ mem_insert_self x T : x ∈ insert y U)).resolve_right
          (outside hx u')
        subst y
        have tu := congrArg (fun W : Finset α => W.erase x) eq
        simp only [erase_insert (outside hx t'), erase_insert (outside hx u')] at tu
        rw [tu]
    rw [card_sigma] at count
    have lower : 8 * old.card ≤ 2 * ∑ x ∈ A, (good x).card := by
      rw [mul_sum]
      exact (Nat.mul_le_mul_right _ (big i hiI)).trans
        (by simpa using sum_le_sum (s := A) (fun x _ => half x))
    change 4 * old.card ≤ _
    omega

theorem independent_transversal
    (R : α → α → Prop) (hs : ∀ u v, R u v → R v u) (hi : ∀ u, ¬ R u u)
    (hdeg : ∀ u : α, ∀ T : Finset α, (∀ v ∈ T, R u v) → T.card ≤ 2)
    (part : α → ι) (S : Finset α) (I : Finset ι)
    (hbig : ∀ i ∈ I, 8 ≤ (S.filter (fun x => part x = i)).card) :
    ∃ f : {i // i ∈ I} → α, (∀ i, f i ∈ S ∧ part (f i) = i.1) ∧ ∀ i j, ¬ R (f i) (f j) := by
  classical
  have pos : 0 < (choices R part S I).card := by
    induction I using Finset.strongInductionOn with
    | _ I ih =>
      rcases I.eq_empty_or_nonempty with rfl | ⟨i,hiI⟩
      · exact card_pos.mpr ⟨∅,(mem_choices R part S).mpr (by simp)⟩
      have p := ih _ (erase_ssubset hiI) (fun j hj => hbig j (mem_of_mem_erase hj))
      have g := growth R part S hs hi hdeg I hbig i hiI
      omega
  obtain ⟨T,hT⟩ := card_pos.mp pos
  obtain ⟨sub,_,hit,_,ind⟩ := (mem_choices R part S).mp hT
  choose f hf using fun i : {i // i ∈ I} => hit i i.2
  exact ⟨f, fun i => ⟨sub (hf i).1,(hf i).2⟩, fun i j => ind _ (hf i).1 _ (hf j).1⟩

end BK9.Transversal
