import BoundaryNoCut

/-! # One component sends at most four arrivals -/
namespace ThreeEdges.Boundary
open Function Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest ThreeEdges.Fours ThreeEdges.Bits
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D S L P Q R : Finset V} {x y z : V}
local notation "Hh" => hi G S
local notation "Ll" => lo G S

variable {A B U T H : Finset V} {v : V} {w : V → ℤ}
    {c d f : V → ℕ} {a b : ℕ}

namespace ReturnTree
variable {C B : Finset (Finset V)}

open ThreeEdges.Cut

theorem arrival_bound (m : Core G S) (tri : ∀ v ∈ Hh, degIn G Hh v = 2)
    (t : Terminal G S C) (j : P ∉ C) (send : ∀ y ∈ T, ∃ D ∈ C, Passage G S D P y) :
    T.card ≤ 4 ∧ (T.card = 4 → ∀ i ∈ T, ∃ k ∈ T, G.Adj i k) := by
  have sub : T ⊆ Hh := by
    intro y l
    obtain ⟨_,_,e⟩ := send y l
    exact (mem_filter.mp e.port).1
  apply cluster_bound m sub
  · intro A l s q
    obtain ⟨D,i⟩ := t.some
    apply no_convergence m.crit m.degree tri s q (t.members _ i) (show D ≠ P from fun h => j (h ▸ i))
    intro y h
    obtain ⟨U,k,e⟩ := send _ (l h)
    exact ⟨U,e,(t.cross m.degree tri k j e).2.2,t.avoiding k i j⟩
  exact fun _ l s q => no_three_arrivals m.crit m.degree tri t j s q (fun y h => send y (l h))

#print axioms arrival_bound
end ReturnTree
end ThreeEdges.Boundary
