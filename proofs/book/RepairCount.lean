import PaletteCut
import LowComponents

/-! # A transposition argument for meeting many rectangles with one permutation -/
namespace ThreeEdges.Alignment
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest ThreeEdges.Palette
open scoped Classical
variable {k : ℕ} {P Q U W : Finset ℕ} {f : Equiv.Perm ℕ}

def Hits (f : Equiv.Perm ℕ) (P Q : Finset ℕ) : Prop :=
  ∃ a ∈ P, f a ∈ Q

def OnPalette (k : ℕ) (f : Equiv.Perm ℕ) := ∀ a < k, f a < k

def flip (f : Equiv.Perm ℕ) (e : ℕ × ℕ) := f.trans (Equiv.swap e.1 e.2)

theorem flip_ok (r : OnPalette k f) {e : ℕ × ℕ} (i : e.1 < k) (j : e.2 < k) :
    OnPalette k (flip f e) := by
  intro x m
  have := r _ m
  simp only [flip,Equiv.trans_apply,Equiv.swap_apply_def]
  split_ifs <;> omega

/-- A satisfied request can be lost only by swapping a witness with
a colour outside both sets. Disjoint repair sets count each swap once. -/
theorem veto {n : ℕ} (r : OnPalette k f) (p : P ⊆ range k) (q : Q ⊆ range k)
    (u : U ⊆ range k) (w : W ⊆ range k) (dis : Disjoint U W)
    (hit : Hits f P Q) (cost : k + 1 ≤ P.card + Q.card + n) :
    ((U ×ˢ W).filter (fun e => ¬ Hits (flip f e) P Q)).card ≤ n := by
  obtain ⟨a,i,j⟩ := hit
  let X := (U ×ˢ W).filter (fun e => ¬ Hits (flip f e) P Q)
  change X.card ≤ n
  by_cases ne : X.Nonempty
  swap
  · rw [show X = ∅ from not_nonempty_iff_eq_empty.mp ne]
    simp
  have loc (e : ℕ × ℕ) (l : e ∈ X) (x) (m : x ∈ P) (h : f x ∈ Q) :
      f x = e.1 ∨ f x = e.2 := by
    by_contra! b
    apply (mem_filter.mp l).2
    exact ⟨x,m,by simpa [flip,Equiv.swap_apply_of_ne_of_ne b.1 b.2] using h⟩
  have sub : P.image f ⊆ range k := image_subset_iff.mpr
    (fun _ m => mem_range.mpr (r _ (mem_range.mp (p m))))
  have one : (P.image f ∩ Q).card ≤ 1 := by
    obtain ⟨e,l⟩ := ne
    have uniq (z) (m : z ∈ P.image f ∩ Q) : z = f a := by
      obtain ⟨b,h⟩ := mem_inter.mp m
      obtain ⟨x,d,rfl⟩ := mem_image.mp b
      by_contra t
      apply (mem_filter.mp l).2
      refine ⟨x,d,?_⟩
      have := loc e l x d h
      have := loc e l a i j
      simp only [flip,Equiv.trans_apply,Equiv.swap_apply_def]
      grind
    exact card_le_one.mpr fun x m y l => (uniq _ m).trans (uniq _ l).symm
  let mate (e : ℕ × ℕ) := flip f e a
  have into (e) (l : e ∈ X) : mate e ∈ range k \ (P.image f ∪ Q) := by
    obtain ⟨h,b⟩ := mem_filter.mp l
    obtain ⟨s,t⟩ := mem_product.mp h
    refine mem_sdiff.mpr ⟨mem_range.mpr (flip_ok r (mem_range.mp (u s))
      (mem_range.mp (w t)) _ (mem_range.mp (p i))),?_⟩
    intro g
    apply b
    rcases mem_union.mp g with v|v
    · obtain ⟨x,m,y⟩ := mem_image.mp v
      refine ⟨x,m,?_⟩
      change Equiv.swap e.1 e.2 (f x) ∈ Q
      rw [y]
      simpa [mate,flip] using j
    exact ⟨a,i,v⟩
  have inj : Set.InjOn mate ↑X := by
    intro e le d ld eq
    obtain ⟨a₁,a₂⟩ := mem_product.mp (mem_filter.mp le).1
    obtain ⟨b₁,b₂⟩ := mem_product.mp (mem_filter.mp ld).1
    have ne₁ : e.1 ≠ d.2 := fun h => disjoint_left.mp dis a₁ (h.symm ▸ b₂)
    have ne₂ : e.2 ≠ d.1 := fun h => disjoint_left.mp dis b₁ (h ▸ a₂)
    have := loc _ le a i j
    have := loc _ ld a i j
    simp only [mate,flip,Equiv.trans_apply,Equiv.swap_apply_def] at eq
    apply Prod.ext <;> grind
  have h := card_le_card_of_injOn mate into inj
  rw [card_sdiff_of_subset (union_subset sub q),card_range] at h
  have eq := card_union_add_card_inter (P.image f) Q
  rw [card_image_of_injective _ f.injective] at eq
  change X.card ≤ n
  omega

variable {ι : Type*} {L : Finset ι} {A B : ι → Finset ℕ} {cost : ι → ℕ}

structure Requests (k : ℕ) (L : Finset ι) (A B : ι → Finset ℕ) (cost : ι → ℕ) : Prop where
  left : ∀ i ∈ L, A i ⊆ range k
  right : ∀ i ∈ L, B i ⊆ range k
  size : ∀ i ∈ L, k + 1 ≤ (A i).card + (B i).card + cost i

def Solved (k : ℕ) (L : Finset ι) (A B : ι → Finset ℕ) :=
  ∃ f, OnPalette k f ∧ ∀ i ∈ L, Hits f (A i) (B i)

/-- Even if there are several replacements, every transposition making
any one of them work has to be vetoed by an old request. -/
theorem repairs (r : Requests k L A B cost)
    (ok : OnPalette k f) (old : ∀ i ∈ L, Hits f (A i) (B i))
    (u : U ⊆ range k) (w : W ⊆ range k) (dis : Disjoint U W)
    {D : Finset (ℕ × ℕ)} (sub : D ⊆ U ×ˢ W)
    (fail : ∀ e ∈ D, ¬∀ i ∈ L, Hits (flip f e) (A i) (B i)) :
    D.card ≤ ∑ i ∈ L, cost i := by
  let F i := (U ×ˢ W).filter (fun e => ¬ Hits (flip f e) (A i) (B i))
  have cover : D ⊆ L.biUnion F := by
    intro e h
    have no := fail _ h
    push Not at no
    obtain ⟨i,a,b⟩ := no
    exact mem_biUnion.mpr ⟨i,a,mem_filter.mpr ⟨sub h,b⟩⟩
  exact ((card_le_card cover).trans card_biUnion_le).trans
    (sum_le_sum fun i a => veto ok (r.left i a) (r.right i a) u w dis (old i a) (r.size i a))

theorem add_request (r : Requests k L A B cost) (s : Solved k L A B)
    (p : P ⊆ range k) (q : Q ⊆ range k) (small : ∑ i ∈ L, cost i < P.card * Q.card) :
    ∃ f, OnPalette k f ∧ Hits f P Q ∧ ∀ i ∈ L, Hits f (A i) (B i) := by
  obtain ⟨f,ok,old⟩ := s
  by_cases good : Hits f P Q
  · exact ⟨f,ok,good,old⟩
  have u : P.image f ⊆ range k := image_subset_iff.mpr
    (fun _ m => mem_range.mpr (ok _ (mem_range.mp (p m))))
  have dis : Disjoint (P.image f) Q := by
    apply Finset.disjoint_left.mpr
    intro v a b
    obtain ⟨x,m,rfl⟩ := mem_image.mp a
    exact good ⟨x,m,b⟩
  by_contra no
  have b := repairs r ok old u q dis (D := P.image f ×ˢ Q) Subset.rfl (by
    intro e h c
    obtain ⟨l,y⟩ := mem_product.mp h
    obtain ⟨x,m,z⟩ := mem_image.mp l
    apply no
    refine ⟨_,flip_ok ok (mem_range.mp (u l)) (mem_range.mp (q y)),⟨x,m,?_⟩,c⟩
    simpa [flip,z] using y)
  rw [card_product,card_image_of_injective _ f.injective] at b
  exact small.not_ge b

theorem solve (r : Requests k L A B cost)
    (nonempty : ∀ i ∈ L, (A i).Nonempty ∧ (B i).Nonempty) (small : ∑ i ∈ L, cost i < k) :
    Solved k L A B := by
  classical
  induction L using Finset.induction_on with
  | empty => exact ⟨Equiv.refl _,fun _ h => h,by simp⟩
  | @insert i L n ih =>
    rw [sum_insert n] at small
    have sub := subset_insert i L
    have t : Requests k L A B cost :=
      ⟨fun j h => r.left _ (sub h),fun j h => r.right _ (sub h),fun j h => r.size _ (sub h)⟩
    have h := mem_insert_self i L
    have a := r.size i h
    have pos := card_pos.mpr (nonempty i h).1
    have pos' := card_pos.mpr (nonempty i h).2
    have bound : ∑ j ∈ L, cost j < (A i).card * (B i).card := by
      have p : 1 ≤ (A i).card := pos
      have q : 1 ≤ (B i).card := pos'
      nlinarith
    obtain ⟨f,g,l,m⟩ := add_request t (ih t (fun j l => nonempty j (sub l)) (by omega)) (r.left _ h) (r.right _ h) bound
    exact ⟨f,g,fun j d => (mem_insert.mp d).elim (fun e => e.symm ▸ l) (m j)⟩

#print axioms solve

end ThreeEdges.Alignment
