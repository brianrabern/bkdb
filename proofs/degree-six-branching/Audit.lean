import SixBranch

#print axioms BranchSix.degreeSixBranching
#print axioms BranchSix.branchingOfDensity
#print axioms BranchSix.notOre
#print axioms BranchSix.degreeSixBranching_of_KY

-- Count the high neighbours directly, leaving the external premise visible.
example {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ky : BranchSix.KostochkaYanceySix V)
    (deg : ∀ v, G.degree v ≤ 6) (free : G.CliqueFree 6) (bad : ¬ G.Colorable 5) :
    ∃ v, G.degree v = 6 ∧ 3 ≤ ((G.neighborFinset v).filter fun w => G.degree w = 6).card := by
  obtain ⟨v,hv,hn⟩ := BranchSix.degreeSixBranching_of_KY ky deg free bad
  have he : BK9.anchors G (Finset.univ.filter fun w => G.degree w = 6) v =
      (G.neighborFinset v).filter (fun w => G.degree w = 6) := by
    ext x
    simp [and_comm]
  exact ⟨v,hv,by rw [← he]; exact hn⟩
