import PalettePairs

/-! # How many colours can one shore force at a deleted vertex? -/
namespace ThreeEdges.Palette
open Finset SimpleGraph BK9 BK9.V3
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A B M S : Finset V} {x : V} {c : V → ℕ} {n : ℕ}

/-- Colours that cannot be freed on A while the rest of the
deletion keeps the given colouring. -/
noncomputable def locked (G : SimpleGraph V) (S A : Finset V) (n : ℕ) (x : V)
    (c : V → ℕ) : Finset ℕ := by
  classical
  exact (range n).filter fun a => ∀ d, Paint G S n d →
    (∀ v ∈ S \ A, d v = c v) → ∃ v ∈ A, G.Adj x v ∧ d v = a

omit [DecidableRel G.Adj] in
theorem mem_locked {a : ℕ} :
    a ∈ locked G S A n x c ↔ a < n ∧ ∀ d, Paint G S n d →
      (∀ v ∈ S \ A, d v = c v) → ∃ v ∈ A, G.Adj x v ∧ d v = a := by
  classical
  simp only [locked,mem_filter,mem_range]

/-- Each pair consisting of a locked and an absent colour
requires its own edge across the boundary. -/
theorem locked_product (p : Paint G S n c) (sub : A ⊆ S) :
    (locked G S A n x c).card * (n - degIn G A x) ≤ crossing G A (S \ A) := by
  classical
  let P := locked G S A n x c
  let Q := available G A n x c
  let read (e : V × V) :=
    if c e.1 ∈ P then (c e.1,c e.2) else (c e.2,c e.1)
  have sep {a} (h : a ∈ P) : a ∉ Q := by
    obtain ⟨v,k,g,t⟩ := (mem_locked.mp h).2 c p (fun _ _ => rfl)
    exact fun l => (mem_sdiff.mp l).2 (mem_image.mpr ⟨v,mem_anchors.mpr ⟨k,g⟩,t⟩)
  have need : P ×ˢ Q ⊆ (cutEdges G A (S \ A)).image read := by
    rintro ⟨a,b⟩ h
    obtain ⟨ha,hb⟩ := mem_product.mp h
    have an := (mem_locked.mp ha).1
    have bn := mem_range.mp (mem_sdiff.mp hb).1
    let f := Equiv.swap a b
    let d (v : V) := if v ∈ A then f (c v) else c v
    by_contra no
    have cross (i) (l : i ∈ A) (j) (r : j ∈ S \ A) (e : G.Adj i j) : f (c i) ≠ c j := by
      have k : (i,j) ∈ cutEdges G A (S \ A) := mem_cutEdges.mpr ⟨l,r,e⟩
      intro eq
      apply no
      refine mem_image.mpr ⟨(i,j),k,?_⟩
      simp only [f,Equiv.swap_apply_def] at eq
      split_ifs at eq with u v
      · simp [read,u,ha,← eq]
      · have t : b ∉ P := fun b' => sep b' hb
        simp [read,v,t,← eq]
      exact (p.2 i (sub l) j (mem_sdiff.mp r).1 e eq).elim
    have pd : Paint G S n d := by
      constructor
      · intro v k
        have := p.1 v k
        simp only [d,f,Equiv.swap_apply_def]
        split_ifs <;> omega
      intro u k v l e
      by_cases r : u ∈ A <;> by_cases t : v ∈ A <;> simp only [d,r,t,↓reduceIte]
      · exact f.injective.ne (p.2 u k v l e)
      · exact cross u r v (mem_sdiff.mpr ⟨l,t⟩) e
      · exact (cross v t u (mem_sdiff.mpr ⟨k,r⟩) e.symm).symm
      exact p.2 u k v l e
    obtain ⟨v,k,e,t⟩ := (mem_locked.mp ha).2 d pd (fun _ l => ite_eq_right (mem_sdiff.mp l).2)
    have eq : c v = b := f.injective ((ite_eq_left (e := c v) k).symm.trans
      (t.trans (Equiv.swap_apply_right a b).symm))
    exact (mem_sdiff.mp hb).2 (mem_image.mpr ⟨v,mem_anchors.mpr ⟨k,e⟩,eq⟩)
  have le := (card_le_card need).trans card_image_le
  rw [card_product,card_cutEdges] at le
  exact (Nat.mul_le_mul_left _ (Nat.sub_le_iff_le_add.mpr slots)).trans le

#print axioms locked_product
end ThreeEdges.Palette
