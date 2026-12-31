import RepairCount

/-! # Join two colourings and satisfy additional requests across the cut -/
namespace ThreeEdges.Alignment
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest ThreeEdges.Palette
open scoped Classical
variable {k : ℕ} {P Q U W : Finset ℕ} {f : Equiv.Perm ℕ}

variable {ι : Type*} {L : Finset ι} {M N : ι → Finset ℕ} {cost : ι → ℕ}

/-- With no slack, add a request with two choices on each side last. -/
theorem last_request (r : Requests k L M N cost)
    (pos : ∀ i ∈ L, (M i).Nonempty ∧ (N i).Nonempty)
    (small : ∑ i ∈ L, cost i ≤ k)
    (last : ∃ i ∈ L, 0 < cost i ∧ 2 ≤ (M i).card ∧ 2 ≤ (N i).card) :
    Solved k L M N := by
  classical
  obtain ⟨i,h,a,b,d⟩ := last
  have sub := erase_subset i L
  have t : Requests k (L.erase i) M N cost :=
    ⟨fun _ j => r.left _ (sub j),fun _ j => r.right _ (sub j),fun _ j => r.size _ (sub j)⟩
  have e := add_sum_erase L cost h
  have v := r.size i h
  have s := solve t (fun _ j => pos _ (sub j)) (by omega)
  have le : ∑ j ∈ L.erase i, cost j < (M i).card * (N i).card := by
    nlinarith [Nat.mul_le_mul b d]
  obtain ⟨f,ok,l,m⟩ := add_request t s (r.left _ h) (r.right _ h) le
  refine ⟨_,ok,fun j u => ?_⟩
  by_cases eq : j = i
  · exact eq.symm ▸ l
  exact m j (mem_erase.mpr ⟨eq,u⟩)

def Fits (k base : ℕ) (L : Finset ι) (M N : ι → Finset ℕ) (cost : ι → ℕ) :=
  base + ∑ i ∈ L, cost i < k ∨
    (base + ∑ i ∈ L, cost i ≤ k ∧ ∃ i ∈ L, 0 < cost i ∧ 2 ≤ (M i).card ∧ 2 ≤ (N i).card)

theorem avoid (r : Requests k L M N cost)
    (pos : ∀ i ∈ L, (M i).Nonempty ∧ (N i).Nonempty)
    {E : Finset (ℕ × ℕ)} (edges : E ⊆ range k ×ˢ range k)
    (two : 2 ≤ k) (small : Fits k E.card L M N cost) :
    ∃ f, OnPalette k f ∧ (∀ e ∈ E, f e.1 ≠ e.2) ∧ ∀ i ∈ L, Hits f (M i) (N i) := by
  let R := E.disjSum L
  let H := Sum.elim (fun e : ℕ × ℕ => ({e.1} : Finset ℕ)) M
  let J := Sum.elim (fun e : ℕ × ℕ => (range k).erase e.2) N
  let g := Sum.elim (fun _ : ℕ × ℕ => 1) cost
  have b (e : ℕ × ℕ) (h : e ∈ E) : ((range k).erase e.2).card = k-1 := by
    rw [card_erase_of_mem (mem_product.mp (edges h)).2,card_range]
  have all : Requests k R H J g := by
    constructor
    · intro a h
      rcases mem_disjSum.mp h with ⟨e,i,rfl⟩|⟨j,i,rfl⟩
      · exact singleton_subset_iff.mpr (mem_product.mp (edges i)).1
      exact r.left _ i
    · intro a h
      rcases mem_disjSum.mp h with ⟨e,i,rfl⟩|⟨j,i,rfl⟩
      · exact erase_subset ..
      exact r.right _ i
    intro a h
    rcases mem_disjSum.mp h with ⟨e,i,rfl⟩|⟨j,i,rfl⟩
    · change k + 1 ≤ ({e.1} : Finset ℕ).card + ((range k).erase e.2).card + 1
      rw [b _ i,card_singleton]; omega
    exact r.size _ i
  have non (a) (h : a ∈ R) : (H a).Nonempty ∧ (J a).Nonempty := by
    rcases mem_disjSum.mp h with ⟨e,i,rfl⟩|⟨j,i,rfl⟩
    · exact ⟨singleton_nonempty _,card_pos.mp (show 0 < ((range k).erase e.2).card by rw [b _ i]; omega)⟩
    exact pos _ i
  have count : ∑ a ∈ R, g a = E.card + ∑ i ∈ L, cost i := by simp [R,sum_disjSum,g]
  have sol : Solved k R H J := by
    rcases small with l|⟨l,i,m,a,b,c⟩
    · exact solve all non (by rwa [count])
    exact last_request all non (by rwa [count]) ⟨_,inr_mem_disjSum.mpr m,a,b,c⟩
  obtain ⟨f,t,h⟩ := sol
  refine ⟨f,t,fun e i => ?_,fun _ i => h _ (inr_mem_disjSum.mpr i)⟩
  obtain ⟨x,a,l⟩ := h _ (inl_mem_disjSum.mpr i)
  exact (mem_singleton.mp a : x = e.1) ▸ (mem_erase.mp l).1

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A B S X D : Finset V} {x y : V} {c d : V → ℕ}

def paste (A : Finset V) (c d : V → ℕ) (f : Equiv.Perm ℕ) (v : V) :=
  if v ∈ A then f (c v) else d v

theorem join (dis : Disjoint A B) (pc : Paint G A k c) (pd : Paint G B k d)
    (r : Requests k L M N cost) (pos : ∀ i ∈ L, (M i).Nonempty ∧ (N i).Nonempty)
    (two : 2 ≤ k) (small : Fits k (crossing G A B) L M N cost) :
    ∃ f, OnPalette k f ∧ Paint G (A ∪ B) k (paste A c d f) ∧
      ∀ i ∈ L, Hits f (M i) (N i) := by
  let E := (cutEdges G A B).image fun e => (c e.1,d e.2)
  have sub : E ⊆ range k ×ˢ range k := by
    intro e h
    obtain ⟨p,i,rfl⟩ := mem_image.mp h
    obtain ⟨a,b,_⟩ := mem_cutEdges.mp i
    exact mem_product.mpr ⟨mem_range.mpr (pc.1 _ a),mem_range.mpr (pd.1 _ b)⟩
  have le : E.card ≤ crossing G A B := card_image_le.trans (card_cutEdges ..).le
  obtain ⟨f,t,h,u⟩ := avoid r pos sub two (by
    rcases small with a|⟨a,b⟩
    · exact Or.inl (by omega)
    exact Or.inr ⟨by omega,b⟩)
  have left (v) (i : v ∈ A) : paste A c d f v = f (c v) := ite_eq_left i
  have right (v) (i : v ∈ B) : paste A c d f v = d v :=
    ite_eq_right (Finset.disjoint_right.mp dis i)
  have cross (x) (i : x ∈ A) (y) (j : y ∈ B) (e : G.Adj x y) : f (c x) ≠ d y :=
    h _ (mem_image.mpr ⟨(x,y),mem_cutEdges.mpr ⟨i,j,e⟩,rfl⟩)
  refine ⟨_,t,⟨fun v i => ?_,fun x i y j e => ?_⟩,u⟩
  · rcases mem_union.mp i with a|a
    · rw [left _ a]; exact t _ (pc.1 _ a)
    rw [right _ a]; exact pd.1 _ a
  rcases mem_union.mp i with a|a <;> rcases mem_union.mp j with b|b
  · rw [left _ a,left _ b]; exact f.injective.ne (pc.2 _ a _ b e)
  · rw [left _ a,right _ b]; exact cross _ a _ b e
  · rw [right _ a,left _ b]; exact (cross _ b _ a e.symm).symm
  rw [right _ a,right _ b]; exact pd.2 _ a _ b e

end ThreeEdges.Alignment
