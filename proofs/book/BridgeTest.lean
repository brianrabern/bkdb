import CommonPiece

/-! # A test made before following the walk

Remove vertices excluded by trials. Continue removing a vertex when its
previously removed neighbours leave fewer than four places. Test the
remaining graph separately on each bridgeless piece.
-/
namespace ThreeEdges
open Finset SimpleGraph BK9 BK9.V3 CommonPiece
variable {V : Type} [DecidableEq V] {G J K : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj] [DecidableRel K.Adj]
  {A P T W L : Finset V} {x w : V}

/-- A certificate that all first contacts are confined to P.
The rank is a deletion order. Ties are allowed. -/
def Walk.Prunes (p : Walk G A L x) (P : Finset V) (rank : V → ℕ) :=
  ∀ v ∈ A, v ∉ P → p.Misses v ∨
    degIn G (insert x A) v + (if v ∈ L then 1 else 0) <
      4 + degIn G ((A \ P).filter fun u => rank u < rank v) v

theorem Walk.Prunes.kept {p : Walk G A L x} {rank : V → ℕ} (h : p.Prunes P rank)
    (r : Return G K A T W L x)
    (law : ∀ v w, p.trial v w → ∀ z ∈ T, z ≠ v → G.Adj w z → G.Adj v z) :
    A ∩ T ⊆ P := by
  intro v
  induction v using (measure rank).wf.induction with
  | h v ih =>
    intro hv
    by_contra no
    obtain ⟨a,t⟩ := mem_inter.mp hv
    rcases h v a no with ⟨i,j,tr,ne,e,f⟩ | lt
    · exact f (law _ _ tr v t ne e)
    let U := (A \ P).filter fun u => rank u < rank v
    have dis : Disjoint (anchors G U v) T := by
      apply Finset.disjoint_left.mpr
      intro u hu ut
      obtain ⟨ud,k⟩ := mem_filter.mp (mem_anchors.mp hu).1
      exact (mem_sdiff.mp ud).2 (ih u k (mem_inter.mpr ⟨(mem_sdiff.mp ud).1,ut⟩))
    have near : anchors G U v ⊆ anchors G A v :=
      filter_subset_filter _ ((filter_subset ..).trans sdiff_subset)
    exact lt.not_ge ((r.cost t near dis).trans (r.capacity v hv))

theorem Return.exit_at_most_one (r : Return G K A T W L x)
    (outside : w ∉ A) (here : w ∈ W) (v : V) (hv : v ∈ A ∩ T)
    (link : G.Adj x v → G.Adj w v) :
    degIn K ((T \ A).erase w) v ≤ if v ∈ L then 1 else 0 := by
  let B := (T \ A).erase w
  have dis : Disjoint (insert w A) B :=
    disjoint_insert_left.mpr ⟨notMem_erase _ _,disjoint_sdiff.mono_right (erase_subset ..)⟩
  have sub : insert w A ∪ B ⊆ W := union_subset (insert_subset here r.stays)
    (((erase_subset ..).trans sdiff_subset).trans r.inside)
  have cap := ((degIn_mono (G := G) sub v).trans (r.capacity v hv))
  rw [degIn_union dis,K6Free.degIn_insert_of_notMem outside,
    K6Free.degIn_insert_of_notMem r.left] at cap
  have le : degIn K B v ≤ degIn G B v := card_le_card fun _ h =>
    mem_anchors.mpr ⟨(mem_anchors.mp h).1,r.host (mem_anchors.mp h).2⟩
  have imp : G.Adj v x → G.Adj v w := fun e => (link e.symm).symm
  change degIn K B v ≤ _
  split_ifs at * <;> first | omega | tauto

/-- In particular, it suffices to separate every pair of potential
exit vertices by a bridge in P (or put them in different components).
No bound on their total number is needed. -/
theorem Walk.bridge_test (p : Walk G A L x) {rank : V → ℕ}
    (prune : p.Prunes P rank) (trial : p.trial w x)
    (old : CriticalOn J (insert x A)) (host : J ≤ G)
    (degree : degIn J (insert x A) x ≤ 5) (col : ColOn G A 4)
    (outside : w ∉ A) (few : degIn G A w ≤ 3) :
    ∃ D ⊆ P, Solid G D ∧ ∃ u ∈ D ∩ L, ∃ v ∈ D ∩ L, u ≠ v := by
  classical
  obtain ⟨W,T,K,r,here,cap,law⟩ := p.first
  have link : ∀ v ∈ A ∩ T, G.Adj x v → G.Adj w v := fun v h =>
    law w x trial v (mem_inter.mp h).2 (fun e => outside (e ▸ (mem_inter.mp h).1))
  have le : w ∈ T → degIn K T w ≤ 5 := fun t =>
    le_trans (card_le_card (show anchors K T w ⊆ anchors G T w from fun _ h =>
      mem_anchors.mpr ⟨(mem_anchors.mp h).1,r.host (mem_anchors.mp h).2⟩)) (cap w t)
  obtain ⟨D,sub,_,solid,_,two,_⟩ := r.common_piece old host degree col outside few le link
  rw [crossing_comm] at two
  have paid := sum_le_sum (s := D) fun v h =>
    r.exit_at_most_one outside (here w trial) v (sub h) (link v (sub h))
  rw [← card_filter,filter_mem_eq_inter] at paid
  exact ⟨D,sub.trans (prune.kept r law),solid,one_lt_card.mp (two.trans paid)⟩

#print axioms Walk.bridge_test
end ThreeEdges
