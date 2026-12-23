import DirectChoice

/-! # XIV §4. Reserve one triangle position while avoiding a prescribed opposite row. -/
namespace BK9.V3.Direct.Frame
open Finset Reverse MuleLists MuleLemmas Tips
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A : Finset V} {q y v : V} (f : Frame G A q y)

theorem spare_cross (m : Minimum G) (left : ∀ a ∈ A, ∃ b ∈ f.B, ¬ G.Adj a b)
    (hv : v ∈ f.B) (x : V) : ∃ s ∈ A, s ≠ x ∧ ¬ G.Adj s v := by
  obtain ⟨z,hz,mz⟩ := f.cross v hv
  by_contra! all
  have eq : z = x := by_contra fun ne => mz (all z hz ne)
  subst x
  let C := f.T ∪ A.erase z
  have vo := disjoint_right.mp f.apart (mem_union_right _ hv)
  have sub : f.T ⊆ C := subset_union_left
  have d : Tips.Display G C z v := by
    refine ⟨?_,?_,fun e => disjoint_left.mp f.separate hz (e.symm ▸ hv),mz,?_,?_⟩
    · intro a i b j ne
      rcases mem_union.mp i with k|k <;> rcases mem_union.mp j with l|l
      · exact f.five.isClique (mem_union_left _ k) (mem_union_left _ l) ne
      · exact f.centre.full _ k _ (mem_union_left _ (mem_erase.mp l).2)
      · exact (f.centre.full _ l _ (mem_union_left _ (mem_erase.mp k).2)).symm
      exact f.triangle.isClique (mem_erase.mp k).2 (mem_erase.mp l).2 ne
    · unfold C
      rw [card_union_of_disjoint (f.apart.mono_right
        ((erase_subset ..).trans subset_union_left)),card_erase_of_mem hz,f.triangle.card_eq]
      have := f.centre.size
      omega
    · intro a i
      rcases mem_union.mp i with k|k
      · exact (f.centre.full _ k _ (mem_union_left _ hz)).symm
      exact f.triangle.isClique hz (mem_erase.mp k).2 (mem_erase.mp k).1.symm
    · intro a i
      rcases mem_union.mp i with k|k
      · exact (f.centre.full _ k _ (mem_union_right _ hv)).symm
      exact (all a (mem_erase.mp k).2 (mem_erase.mp k).1).symm
  obtain ⟨a,ha,ne,_⟩ := spare f.triangle.card_eq z z
  obtain ⟨u,hu,miss⟩ := left a ha
  have uv : u ≠ v := fun e => miss (e.symm ▸ all _ ha ne)
  have un : u ∉ A := disjoint_right.mp f.separate hu
  have ut := disjoint_right.mp f.apart (mem_union_right _ hu)
  have uz : u ≠ z := fun e => un (e.symm ▸ hz)
  have o : u ∈ Tips.exterior C z v := by simp [Tips.exterior,C,un,ut,uz,uv]
  have cap := d.partial_contacts m.childMinimal o (sub f.tip)
    (mem_union_right _ (mem_erase.mpr ⟨ne,ha⟩)) (f.centre.full _ f.tip _ (mem_union_right _ hu)) miss
  have l := le_degIn_of_subset (G := G) (v := u) (D := C ∪ {z,v}) (T := insert v f.T)
    (insert_subset (by simp) (sub.trans subset_union_left)) (by
      intro b i
      rcases mem_insert.mp i with rfl|k
      · exact f.five.isClique (mem_union_right _ hu) (mem_union_right _ hv) uv
      exact (f.centre.full _ k _ (mem_union_right _ hu)).symm)
  rw [card_insert_of_notMem vo] at l
  have := f.centre.size
  omega

end BK9.V3.Direct.Frame
