import PaletteCut

/-! # The degree of the deleted vertex pays for a small cut -/
namespace ThreeEdges.Palette
open Finset SimpleGraph BK9 BK9.V3
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A B S : Finset V} {x : V} {c d : V → ℕ} {n : ℕ}

theorem erase_paint {k} (ok : Paint G (insert x A) k c) :
    Paint G A k c ∧ c x ∈ available G A k x c := by
  have pin := mem_insert_self x A
  refine ⟨⟨fun _ h => ok.1 _ (mem_insert_of_mem h),fun _ h _ l =>
    ok.2 _ (mem_insert_of_mem h) _ (mem_insert_of_mem l)⟩,
    mem_sdiff.mpr ⟨mem_range.mpr (ok.1 _ pin),?_⟩⟩
  rintro e
  obtain ⟨u,h,eq⟩ := mem_image.mp e
  obtain ⟨ua,xu⟩ := mem_anchors.mp h
  exact ok.2 _ pin _ (mem_insert_of_mem ua) xu eq.symm

private theorem half {k} (h : Crit G k S) (cov : S = insert x (A ∪ B))
    (out : x ∉ A ∪ B) (dis : Disjoint A B) (pos : B.Nonempty) :
    ∃ c, Paint G A k c ∧ c x ∈ available G A k x c := by
  obtain ⟨b,hb⟩ := pos
  have off : b ∉ insert x A := by
    simp only [mem_insert,not_or]
    exact ⟨fun eq => out (mem_union_right _ (eq ▸ hb)),disjoint_right.mp dis hb⟩
  have sub : insert x A ⊆ S.erase b := by
    rw [cov]
    exact fun i hi => mem_erase.mpr ⟨fun e => off (e ▸ hi),insert_subset_insert _ subset_union_left hi⟩
  obtain ⟨c,bd,pc⟩ := h.2 b (cov.ge (mem_insert_of_mem (mem_union_right _ hb)))
  exact ⟨c,erase_paint ⟨fun _ h => bd _ (sub h),fun _ h _ l => pc _ (sub h) _ (sub l)⟩⟩

variable (h : Crit G (n+1) S) (hx : x ∈ S)
    (cov : S.erase x = A ∪ B) (dis : Disjoint A B) (a : A.Nonempty) (b : B.Nonempty)
include h hx cov dis a b

/-- Equality forces every exit to miss the deleted vertex at both ends. -/
theorem small_cut (few : crossing G A B < n) :
    2*n + 1 ≤ crossing G A B + degIn G S x ∧
    (crossing G A B + degIn G S x = 2*n + 1 →
      ∀ u ∈ A, ∀ v ∈ B, G.Adj u v → ¬ G.Adj x u ∧ ¬ G.Adj x v) := by
  have full : S = insert x (A ∪ B) := by rw [← cov,insert_erase hx]
  have out : x ∉ A ∪ B := cov ▸ notMem_erase x S
  obtain ⟨c,pc,cx⟩ := half h full out dis b
  obtain ⟨d,pd,dx⟩ := half h (full.trans (by rw [union_comm])) (by rwa [union_comm]) dis.symm a
  let P := available G A (n+1) x c
  let Q := available G B (n+1) x d
  have p : 1 ≤ P.card := card_pos.mpr ⟨_,cx⟩
  have q : 1 ≤ Q.card := card_pos.mpr ⟨_,dx⟩
  have add : P.card + Q.card ≤ P.card * Q.card + 1 := by
    nlinarith
  have sa : n+1 ≤ P.card + degIn G A x := slots
  have sb : n+1 ≤ Q.card + degIn G B x := slots
  have sum : degIn G A x + degIn G B x ≤ degIn G S x := by
    rw [← degIn_union dis,← cov]
    exact degIn_mono (erase_subset ..) _
  have cost : P.card * Q.card ≤ crossing G A B :=
    product_bound h.1 full out dis pc pd few
  refine ⟨by omega,?_⟩
  intro eq u hu v hv uv
  have exactPairs := exact_rectangle h.1 full out dis pc pd few (show
    crossing G A B ≤ P.card * Q.card by omega)
  obtain ⟨l,r⟩ := mem_product.mp (exactPairs.ge
    (mem_image_of_mem _ (show (u,v) ∈ cutEdges G A B from mem_cutEdges.mpr ⟨hu,hv,uv⟩)))
  exact ⟨fun e => (mem_sdiff.mp l).2 (mem_image_of_mem c (mem_anchors.mpr ⟨hu,e⟩)),
    fun e => (mem_sdiff.mp r).2 (mem_image_of_mem d (mem_anchors.mpr ⟨hv,e⟩))⟩

/-- In particular deleting a vertex of degree at most k leaves every
nontrivial edge cut of size at least k-1. -/
theorem deletion_bound :
    2*n + 1 ≤ crossing G A B + degIn G S x ∨ n ≤ crossing G A B := by
  by_cases few : crossing G A B < n
  · exact .inl (small_cut h hx cov dis a b few).1
  exact .inr (le_of_not_gt few)

theorem low_deletion (low : degIn G S x ≤ n+1) : n ≤ crossing G A B := by
  rcases deletion_bound h hx cov dis a b with le|le <;> omega

#print axioms small_cut
#print axioms low_deletion
end ThreeEdges.Palette
