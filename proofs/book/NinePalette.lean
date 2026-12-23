import NineAvoid

/-! # Colour the four before the triangle -/

namespace ThreeEdges.Support.Policy
open Finset BK9
variable {V : Type} [DecidableEq V] {D R : Finset V}
    {N : V → Finset V} {L : V → Finset ℕ} {A B C : Finset ℕ} {x v : V}

namespace Avoid

def fans (R : Finset V) (N : V → Finset V) (v : V) := R.filter fun x => v ∈ N x

structure Palette (D R : Finset V) (N : V → Finset V) (L : V → Finset ℕ) : Prop where
  four : D.card = 4
  reps : R.card = 4
  pair : ∀ x ∈ R, N x ⊆ D ∧ (N x).card = 2
  cover : ∀ v ∈ D, 1 ≤ (fans R N v).card
  body : ∀ v ∈ D, 2 + (fans R N v).card ≤ (L v).card
  big : ∀ x ∈ R, 4 ≤ (L x).card

def Paint (D : Finset V) (L : V → Finset ℕ) (f : V → ℕ) :=
  (∀ v ∈ D, f v ∈ L v) ∧ Set.InjOn f ↑D

def left (L : V → Finset ℕ) (N : V → Finset V) (f : V → ℕ) (x : V) :=
  L x \ (N x).image f

variable (p : Palette D R N L)
include p

theorem Palette.sum : ∑ v ∈ D, (fans R N v).card = 8 := by
  let r (v x : V) := v ∈ N x
  change ∑ v ∈ D, (R.bipartiteAbove r v).card = _
  rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
  have eq (x) (h : x ∈ R) : D.bipartiteBelow r x = N x :=
    Finset.ext fun _ => mem_filter.trans (and_iff_right_of_imp ((p.pair x h).1 ·))
  calc
    _ = ∑ _x ∈ R, 2 := sum_congr rfl fun x h => by rw [eq x h,(p.pair x h).2]
    _ = 8 := by simp [p.reps]

theorem Palette.other (hv : v ∈ D) : ∃ w ∈ D.erase v, 2 ≤ (fans R N w).card := by
  by_contra! no
  have le : ∑ w ∈ D.erase v, (fans R N w).card ≤ (D.erase v).card * 1 := by
    rw [← smul_eq_mul,← sum_const]
    exact sum_le_sum fun w h => Nat.le_of_lt_succ (no w h)
  have eq := p.sum
  rw [← add_sum_erase _ _ hv] at eq
  rw [card_erase_of_mem hv,p.four] at le
  have hi : (fans R N v).card ≤ R.card := card_filter_le ..
  have := p.reps
  omega

theorem Palette.paint (hv : v ∈ D) {a : ℕ} (ha : a ∈ L v) :
    ∃ f, Paint D L f ∧ f v = a := by
  let M (w) := (L w).erase a
  have hall : ∀ S ⊆ D.erase v, S.card ≤ (S.biUnion M).card := by
    intro S sub
    have use (w) (h : w ∈ S) (large : S.card ≤ 1 + (fans R N w).card) :
        S.card ≤ (S.biUnion M).card := by
      apply le_trans _ (card_le_card (subset_biUnion_of_mem M h))
      have := p.body _ (mem_of_mem_erase (sub h))
      unfold M
      rw [card_erase_eq_ite]
      split <;> omega
    by_cases size : S.card ≤ 2
    · by_cases zero : S.card = 0
      · omega
      obtain ⟨w,h⟩ := card_pos.mp (Nat.pos_of_ne_zero zero)
      have := p.cover _ (mem_of_mem_erase (sub h))
      exact use w h (by omega)
    have le := card_le_card sub
    rw [card_erase_of_mem hv,p.four] at le
    have eq := eq_of_subset_of_card_le sub (by rw [card_erase_of_mem hv,p.four]; omega)
    obtain ⟨w,h,k⟩ := p.other hv
    exact use w (eq.ge h) (by omega)
  obtain ⟨f,mem,inj⟩ := Hyper.clique_sdr hall
  refine ⟨Function.update f v a,⟨?_,?_⟩,Function.update_self ..⟩
  · intro w hw
    by_cases e : w = v
    · simpa [e] using ha
    rw [Function.update_of_ne e]
    exact mem_of_mem_erase (mem w (mem_erase.mpr ⟨e,hw⟩))
  intro u hu w hw eq
  by_cases e : u = v
  · subst u
    by_contra ne
    have ne : v ≠ w := ne
    rw [Function.update_self,Function.update_of_ne ne.symm] at eq
    exact (mem_erase.mp (mem w (mem_erase.mpr ⟨ne.symm,hw⟩))).1 eq.symm
  by_cases z : w = v
  · subst w
    rw [Function.update_of_ne e,Function.update_self] at eq
    exact ((mem_erase.mp (mem u (mem_erase.mpr ⟨e,hu⟩))).1 eq).elim
  rw [Function.update_of_ne e,Function.update_of_ne z] at eq
  exact inj (mem_erase.mpr ⟨e,hu⟩) (mem_erase.mpr ⟨z,hw⟩) eq

theorem Palette.two (f : V → ℕ) (x) (h : x ∈ R) : 2 ≤ (left L N f x).card := by
  have le : ((N x).image f).card ≤ 2 := card_image_le.trans (p.pair x h).2.le
  have := p.big x h
  have := le_card_sdiff ((N x).image f) (L x)
  unfold left
  omega

variable (a : 5 ≤ A.card) (b : 5 ≤ B.card) (c : 5 ≤ C.card)
include a b c
theorem Palette.choose :
    ∃ f, Paint D L f ∧ Win A B C (R.image (left L N f)) := by
  classical
  by_contra! fail
  have bad (f) (hf : Paint D L f) :
      (∀ x ∈ R, (left L N f x).card = 2) ∧ Set.InjOn (left L N f) ↑R := by
    let F := R.image (left L N f)
    have bound : F.card ≤ R.card := card_image_le
    have large (S) (i : S ∈ F) : 2 ≤ S.card := by
      obtain ⟨x,h,rfl⟩ := mem_image.mp i
      exact p.two f x h
    have lb : 3 < (F.filter fun S => S.card = 2).card :=
      lt_of_not_ge fun le => fail f hf (three b c (bound.trans p.reps.le) large a le)
    have le := card_filter_le F (fun S => S.card = 2)
    have := p.reps
    have eq := eq_of_subset_of_card_le (filter_subset (fun S => S.card = 2) F) (by omega)
    exact ⟨fun x h => (mem_filter.mp (eq.ge (mem_image_of_mem (left L N f) h))).2,
      card_image_iff.mp (by change F.card = _; omega)⟩
  have same {v x} (hv : v ∈ D) (high : 2 ≤ (fans R N v).card) (hx : x ∈ R) (e : v ∈ N x) :
      L v = L x ∧ (L x).card = 4 := by
    have pay (f) (hf : Paint D L f) : (N x).image f ⊆ L x ∧ (L x).card = 4 := by
      have eq := (bad f hf).1 x hx
      unfold left at eq
      have lb := p.big x hx
      have ub : ((N x).image f).card ≤ 2 := card_image_le.trans (p.pair x hx).2.le
      have step := card_sdiff_add_card_inter (L x) ((N x).image f)
      have inc := inter_subset_right (s₁ := L x) (s₂ := (N x).image f)
      have := card_le_card inc
      exact ⟨(eq_of_subset_of_card_le inc (by omega)).ge.trans inter_subset_left,by omega⟩
    have ge := p.body v hv
    obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (L v).card by omega)
    obtain ⟨f,hf,_⟩ := p.paint hv ht
    have sz := (pay f hf).2
    refine ⟨eq_of_subset_of_card_le ?_ (by omega),sz⟩
    intro u hu
    obtain ⟨g,hg,rfl⟩ := p.paint hv hu
    exact (pay g hg).1 (mem_image_of_mem _ e)
  have flat (v) (hv : v ∈ D) : (fans R N v).card ≤ 2 := by
    by_contra! many
    obtain ⟨x,h⟩ := card_pos.mp (show 0 < (fans R N v).card by omega)
    obtain ⟨hx,e⟩ := mem_filter.mp h
    obtain ⟨id,sz⟩ := same hv many.le hx e
    have le := p.body v hv
    rw [id,sz] at le
    omega
  have all (v) (hv : v ∈ D) : 2 ≤ (fans R N v).card := by
    have le : ∑ w ∈ D.erase v, (fans R N w).card ≤ (D.erase v).card * 2 := by
      rw [← smul_eq_mul,← sum_const]
      exact sum_le_sum fun w h => flat _ (mem_of_mem_erase h)
    have eq := p.sum
    rw [← add_sum_erase _ _ hv] at eq
    rw [card_erase_of_mem hv,p.four] at le
    omega
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < D.card by rw [p.four]; decide)
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (all _ hv)
  obtain ⟨xr,vx⟩ := mem_filter.mp hx
  obtain ⟨yr,vy⟩ := mem_filter.mp hy
  obtain ⟨ex,sz⟩ := same hv (all _ hv) xr vx
  have ey := (same hv (all _ hv) yr vy).1
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (L v).card by rw [ex,sz]; decide)
  obtain ⟨f,hf,_⟩ := p.paint hv ht
  have common (z) (hz : z ∈ R) : L z = L v := by
    by_contra no
    have comp (w) (hw : w ∈ R) (ew : L v = L w) : N w = D \ N z := by
      apply eq_of_subset_of_card_le
      · intro u hu
        have ud := (p.pair w hw).1 hu
        refine mem_sdiff.mpr ⟨ud,fun uz => no ?_⟩
        exact (same ud (all _ ud) hz uz).1.symm.trans ((same ud (all _ ud) hw hu).1.trans ew.symm)
      rw [card_sdiff_of_subset (p.pair z hz).1,p.four,(p.pair z hz).2,(p.pair w hw).2]
    apply ne ((bad f hf).2 xr yr ?_)
    unfold left
    rw [comp x xr ex,comp y yr ey,← ex,← ey]
  obtain ⟨u,ua,out⟩ := exists_mem_notMem_of_card_lt_card
    (show (L v).card < A.card by rw [ex,sz]; omega)
  apply fail f hf
  apply free b c (card_image_le.trans p.reps.le) _ ua
  · intro S i _
    obtain ⟨z,hz,rfl⟩ := mem_image.mp i
    exact fun h => out ((common _ hz) ▸ (mem_sdiff.mp h).1)
  intro S i
  obtain ⟨z,hz,rfl⟩ := mem_image.mp i
  exact p.two f _ hz

#print axioms Palette.choose
end Avoid
end ThreeEdges.Support.Policy
