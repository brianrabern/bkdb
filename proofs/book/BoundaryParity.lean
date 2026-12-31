import BoundaryBasin

/-! # Parity at the end of a circuit -/
namespace ThreeEdges.Boundary
open Function Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest ThreeEdges.Fours ThreeEdges.Bits
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D S L P Q R : Finset V} {x y z : V}
local notation "Hh" => hi G S
local notation "Ll" => lo G S


variable {A : Finset (Finset V)} {w : V → ℤ}
theorem even_total (b : Base G S D) (d : Component G Ll D) (t : Balanced G w D) :
    (∑ x ∈ ports G Hh D, weight G D w x) = 4 * (∑ v ∈ D, w v) := by
  obtain ⟨c,p⟩ := b.start
  have z : (∑ a ∈ range 4, ∑ v ∈ S \ D,
      if c v = a then weight G D w v else 0) = 4 * (∑ v ∈ D, w v) := by
    rw [sum_congr rfl (fun _ i => exterior_sum b.crit b.low t b.ne p (mem_range.mp i))]
    simp
  rw [sum_comm] at z
  have sub : ports G Hh D ⊆ S \ D := fun _ h => b.outside (mem_filter.mp h).1
  refine Eq.trans (sum_subset sub ?_) (Eq.trans ?_ z)
  · intro v i h
    apply sum_eq_zero
    intro r j
    apply ite_eq_right
    intro e
    have a := mem_sdiff.mp i
    exact h (mem_filter.mpr ⟨mem_sdiff.mpr ⟨a.1,fun m => a.2 (d.closed _ j _ m e)⟩,
      degIn_pos_iff.mpr ⟨r,j,e.symm⟩⟩)
  apply sum_congr rfl
  intro v i
  simp [p.bound v i]

theorem even_pair (b : Base G S D) (d : Component G Ll D)
    (i : x ∈ endsIn G S A D) (j : y ∈ endsIn G S A D) (n : x ≠ y)
    (r : Back G S D x y) (s : Back G S D y x) (t : Balanced G w D) :
    weight G D w x = weight G D w y ∨ weight G D w x = -weight G D w y := by
  obtain ⟨ix,_,_,e⟩ := mem_filter.mp i
  obtain ⟨iy,_,_,f⟩ := mem_filter.mp j
  obtain ⟨c,p⟩ := b.start
  by_cases h : weight G D w x = 0
  · by_cases k : weight G D w y = 0
    · exact .inl (h.trans k.symm)
    obtain ⟨a,l,q⟩ := b.choice p iy
    have v := b.exchange p iy ix n.symm (s.via d f.port n.symm) t k l q
    rcases v with v|v <;> omega
  obtain ⟨a,l,q⟩ := b.choice p ix
  rcases b.exchange p ix iy n (r.via d e.port n) t h l q with k|k
  · exact .inr k.2
  exact .inl k.2

end ThreeEdges.Boundary
