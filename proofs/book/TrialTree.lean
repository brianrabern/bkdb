import PersistRelease

/-! # A tree behind a missed witness neighbour -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {x y w z : V} {R Q D E : Finset V}
open BK9.V3
variable {J : SimpleGraph V} [DecidableRel J.Adj] {W X Y C T : Finset V}
    {K : Holds V} {u v : V}


/-- A tree after deleting x and a low v can only meet the witness
if one of its witness vertices sees both. -/
theorem trial_tree (m : Reverse.Minimum G) (p : Primary G X Y)
    (j : Witness G X J W) (vw : v ∈ W) (low : degIn J W v = 4)
    (ne : x ≠ v) (miss : ¬ G.Adj x v)
    (c : C ∈ counted G ((X.erase x).erase v))
    (apart : x ∈ W → ∀ u ∈ C, u ∈ W → G.Adj x u → ¬ G.Adj v u) : Disjoint C W := by
  obtain ⟨sub,tree,closed⟩ := mem_counted.mp c
  by_contra hit
  obtain ⟨u,uc,uw⟩ := not_disjoint_iff.mp hit
  have ⟨uv,ux,_⟩ : u ≠ v ∧ u ≠ x ∧ u ∈ X := by simpa using sub uc
  have xw : x ∈ W := by
    by_contra no
    have inc : W.erase v ⊆ (X.erase x).erase v := erase_subset_erase _ (fun _ h =>
      mem_erase.mpr ⟨fun e => no (e ▸ h),j.sub h⟩)
    have all := conn_in_closed (j.critical.two_connected.2 v vw) j.edges inc closed
      (not_disjoint_iff.mpr ⟨u,uc,mem_erase.mpr ⟨uv,uw⟩⟩)
    have num := (tree.sparse all ⟨_,mem_erase.mpr ⟨uv,uw⟩⟩).2
      (by rw [card_erase_of_mem vw]; have := j.large p.left; omega)
    have lo := sum_le_sum (s := W) (fun z hz => j.critical.min_degree hz)
    rw [sum_const,smul_eq_mul] at lo
    have eq := incidence_insert (G := J) (notMem_erase v W)
    rw [insert_erase vw] at eq
    have bound := (degIn_mono (G := J) (erase_subset v W) v).trans low.le
    have le : incidences J (W.erase v) ≤ incidences G (W.erase v) :=
      sum_le_sum fun z _ => inside_degree j _ z
    rw [card_erase_of_mem vw] at num
    have := j.large p.left
    unfold incidences at *
    omega
  let A := (W.erase x).erase v
  have ax : x ∉ A := by simp [A]
  have av : v ∉ A := notMem_erase _ _
  have ah : A ⊆ W := (erase_subset ..).trans (erase_subset ..)
  have ut : u ∈ A := mem_erase.mpr ⟨uv,mem_erase.mpr ⟨ux,uw⟩⟩
  have dis {S : Finset V} (sc : S ⊆ C) (sa : S ⊆ A) :
      Disjoint (anchors J S x) (anchors J S v) := by
    apply Finset.disjoint_left.mpr
    intro z h k
    obtain ⟨zs,xz⟩ := mem_anchors.mp h
    exact apart xw z (sc zs) (ah (sa zs)) (j.edges xz) (j.edges (mem_anchors.mp k).2)
  have dx : degIn J W x ≤ 5 := (card_le_card (j.anchors_le x)).trans (j.upper p (m.degree_le _) xw)
  have cov : W = insert x (insert v A) := by
    unfold A
    rw [insert_erase (mem_erase.mpr ⟨ne.symm,vw⟩),insert_erase xw]
  have inc : A ⊆ C := by
    by_contra h
    obtain ⟨z,za,zc⟩ := not_subset.mp h
    have eq : A \ C ∪ A ∩ C = A := sdiff_union_inter ..
    have pair : PairShores J W (A \ C) (A ∩ C) x v := by
      refine ⟨by rw [eq]; exact cov,eq.symm ▸ ax,eq.symm ▸ av,ne,?_,
        ⟨z,mem_sdiff.mpr ⟨za,zc⟩⟩,⟨_,mem_inter.mpr ⟨ut,uc⟩⟩,?_⟩
      · exact Finset.disjoint_left.mpr fun _ h k => (mem_sdiff.mp h).2 (mem_inter.mp k).2
      intro l hl t ht e
      exact (mem_sdiff.mp hl).2 (closed t (mem_inter.mp ht).2 l
        (erase_subset_erase v (erase_subset_erase x j.sub) (mem_sdiff.mp hl).1) (j.edges e).symm)
    have five := (tree_shore j pair dx (by omega) tree inter_subset_right
      (by rw [disjoint_iff_inter_eq_empty.mp (dis inter_subset_right inter_subset_left)]; simp)).2.2
    omega
  have sum : degIn J A x + degIn J A v ≤ A.card := by
    unfold degIn
    rw [← card_union_of_disjoint (dis inc Subset.rfl)]
    exact card_le_card (union_subset (filter_subset ..) (filter_subset ..))
  have ox : x ∉ insert v A := by simp [ne,ax]
  have xv : ¬ J.Adj x v := fun e => miss (j.edges e)
  have vx : ¬ J.Adj v x := fun e => xv e.symm
  have lo := j.critical.min_degree xw
  rw [cov,add_degree ox,add_degree av] at dx lo low
  simp [xv,vx] at dx lo low
  have den := j.critical.potential_le_five
  rw [potential_degreeSum] at den
  change 9 * (W.card : ℤ) - 2 * (incidences J W : ℤ) ≤ 5 at den
  rw [cov,card_insert_of_notMem ox,card_insert_of_notMem av,incidence_insert ox,
    incidence_insert av,add_degree av,ite_eq_right xv] at den
  have le : incidences J A ≤ incidences G A := sum_le_sum fun z _ => inside_degree j A z
  have small := (tree.sparse inc ⟨u,ut⟩).2 (by omega)
  have big : 9 ≤ A.card → incidences G A + 8 ≤ 4 * A.card :=
    fun h => sparse_eight tree inc ut (.inl h)
  omega

#print axioms trial_tree
end ThreeEdges.Support.Policy
