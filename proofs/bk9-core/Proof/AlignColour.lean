import CriticalLists

/-! # Align two four-colourings on two vertices -/

namespace BK9.V3
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V]
variable {G H F K : SimpleGraph V} {S T D A B : Finset V}
variable {x y u v w : V} {c d : V → ℕ}

omit [DecidableEq V] in
theorem FourOn.restrict (h : FourOn G S c) (sub : T ⊆ S)
    (edges : ∀ a ∈ T, ∀ b ∈ T, H.Adj a b → G.Adj a b) : FourOn H T c :=
  ⟨fun a ha => h.bound a (sub ha), fun a ha b hb e =>
    h.valid a (sub ha) b (sub hb) (edges a ha b hb e)⟩

omit [DecidableEq V] in
theorem FourOn.recolour (h : FourOn G S c) {a b : ℕ} (ha : a < 4) (hb : b < 4) :
    FourOn G S (Equiv.swap a b ∘ c) := by
  refine ⟨fun u hu => ?_, fun u hu v hv e => (Equiv.swap a b).injective.ne
    (h.valid u hu v hv e)⟩
  have := h.bound u hu
  simp only [Function.comp_apply, Equiv.swap_apply_def]
  split_ifs <;> omega

omit [DecidableEq V] in
theorem FourOn.align (h : FourOn G S c) (hx : x ∈ S) (hy : y ∈ S) (ne : c x ≠ c y)
    {a b : ℕ} (ha : a < 4) (hb : b < 4) (diff : a ≠ b) :
    ∃ d, FourOn G S d ∧ d x = a ∧ d y = b ∧ ∀ i j, c i ≠ c j → d i ≠ d j := by
  let p := Equiv.swap (c x) a
  have hp : FourOn G S (p ∘ c) := h.recolour (h.bound _ hx) ha
  have px : p (c x) = a := Equiv.swap_apply_left ..
  have ny : a ≠ p (c y) := px ▸ p.injective.ne ne
  let q := Equiv.swap (p (c y)) b
  refine ⟨q ∘ p ∘ c, hp.recolour (hp.bound _ hy) hb, ?_, Equiv.swap_apply_left ..,
    fun i j neq => q.injective.ne (p.injective.ne neq)⟩
  simp only [Function.comp_apply, px, q, Equiv.swap_apply_def, ny, diff, ↓reduceIte]

end BK9.V3
