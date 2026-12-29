import PaletteCut

/-! # The product bound on arbitrary cuts from ordinary two-colour interchanges -/
namespace ThreeEdges.Palette
open Finset SimpleGraph BK9 BK9.V3
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A B S : Finset V} {x : V} {c d : V → ℕ} {n : ℕ}

variable (bad : ¬ ColOn G S n) (cov : S = insert x (A ∪ B))
    (out : x ∉ A ∪ B) (dis : Disjoint A B) (p : Paint G (A ∪ B) n c)
include bad cov out dis p

/-- Start with a colouring of the whole deletion. Every pair available
on opposite shores occurs on a crossing edge, in one order or the other. -/
theorem pairs :
    (available G A n x c).card * (available G B n x c).card ≤ crossing G A B := by
  classical
  let P := available G A n x c
  let Q := available G B n x c
  have pa : Paint G A n c := ⟨fun _ h => p.1 _ (mem_union_left _ h),
    fun _ h _ l => p.2 _ (mem_union_left _ h) _ (mem_union_left _ l)⟩
  have pb : Paint G B n c := ⟨fun _ h => p.1 _ (mem_union_right _ h),
    fun _ h _ l => p.2 _ (mem_union_right _ h) _ (mem_union_right _ l)⟩
  have off {D : Finset V} {a} (ha : a ∈ available G D n x c) (i) (hi : i ∈ D)
      (e : G.Adj x i) : c i ≠ a := fun eq =>
    (mem_sdiff.mp ha).2 (mem_image.mpr ⟨i,mem_anchors.mpr ⟨hi,e⟩,eq⟩)
  have valid {e : V × V} (h : e ∈ cutEdges G A B) : c e.1 ≠ c e.2 := by
    obtain ⟨l,r,edge⟩ := mem_cutEdges.mp h
    exact p.2 _ (mem_union_left _ l) _ (mem_union_right _ r) edge
  have separate {b} (hb : b ∈ Q) : b ∉ P := by
    intro ha
    obtain ⟨e,h,eq⟩ := clash (mem_range.mp (mem_sdiff.mp hb).1) bad cov out dis
      pa pb (off ha) (off hb)
    exact valid h eq
  let read (e : V × V) :=
    if c e.1 ∈ P then (c e.1,c e.2) else (c e.2,c e.1)
  have sub : P ×ˢ Q ⊆ (cutEdges G A B).image read := by
    rintro ⟨a,b⟩ h
    obtain ⟨ha,hb⟩ := mem_product.mp h
    have an := mem_range.mp (mem_sdiff.mp ha).1
    have bn := mem_range.mp (mem_sdiff.mp hb).1
    let f := Equiv.swap a b
    have pc : Paint G A n (f ∘ c) := by
      refine ⟨?_,fun i hi j hj e => f.injective.ne (pa.2 i hi j hj e)⟩
      intro i hi
      have := pa.1 _ hi
      simp only [Function.comp_apply,f,Equiv.swap_apply_def]
      split_ifs <;> omega
    have ac (i) (hi : i ∈ A) (e : G.Adj x i) : (f ∘ c) i ≠ b :=
      fun eq => off ha i hi e (f.injective (eq.trans (Equiv.swap_apply_left a b).symm))
    obtain ⟨e,he,eq⟩ := clash bn bad cov out dis pc pb ac (off hb)
    refine mem_image.mpr ⟨e,he,?_⟩
    simp only [Function.comp_apply,f,Equiv.swap_apply_def] at eq
    split_ifs at eq with l r
    · simp [read,l,show a ∈ P from ha,eq]
    · simp [read,r,separate hb,eq]
    exact (valid he eq).elim
  have bound := (card_le_card sub).trans card_image_le
  rwa [card_product,card_cutEdges] at bound

omit p in
/-- The cut pays for every pair of missing colours, even when
the neighbourhood of x is much larger than the palette. -/
theorem degree_product (paint : ColOn G (A ∪ B) n) :
    (n - degIn G A x) * (n - degIn G B x) ≤ crossing G A B := by
  obtain ⟨g,bound,ok⟩ := paint
  refine le_trans ?_ (pairs bad cov out dis (c := g) ⟨bound,ok⟩)
  exact Nat.mul_le_mul (Nat.sub_le_iff_le_add.mpr slots) (Nat.sub_le_iff_le_add.mpr slots)

#print axioms degree_product
end ThreeEdges.Palette
