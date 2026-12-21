import BK9.Basic

open Finset

namespace BK9

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- `J` is an independent set. -/
def Indep (G : SimpleGraph V) (J : Finset V) : Prop := ∀ a ∈ J, ∀ b ∈ J, ¬ G.Adj a b

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem Indep.mono {J K : Finset V} (hJ : Indep G J) (h : K ⊆ J) : Indep G K :=
  fun a ha b hb => hJ a (h ha) b (h hb)

omit [DecidableRel G.Adj] in
/-- A colouring of the complement of an independent set extends with one more colour. -/
theorem colOn_succ_of_compl {I D : Finset V} (hI : Indep G I) {k : ℕ} (h : ColOn G (D \ I) k) :
    ColOn G D (k + 1) := by
  obtain ⟨c, hk, hc⟩ := h
  refine ⟨fun v => if v ∈ I then k else c v, ?_, ?_⟩
  · intro v hv
    by_cases h : v ∈ I
    · simp [h]
    · simp only [h, ite_false]
      exact (hk v (mem_sdiff.mpr ⟨hv, h⟩)).trans (Nat.lt_succ_self k)
  · intro u hu v hv huv
    by_cases h1 : u ∈ I <;> by_cases h2 : v ∈ I <;> simp only [h1, h2, ite_true, ite_false]
    · exact absurd huv (hI u h1 v h2)
    · exact (hk v (mem_sdiff.mpr ⟨hv, h2⟩)).ne'
    · exact (hk u (mem_sdiff.mpr ⟨hu, h1⟩)).ne
    · exact hc u (mem_sdiff.mpr ⟨hu, h1⟩) v (mem_sdiff.mpr ⟨hv, h2⟩) huv

end BK9
