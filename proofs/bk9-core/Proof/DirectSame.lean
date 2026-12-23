import DirectShared

/-! # XIV §4.1. The single unjoined prescription on the shared six. -/
namespace BK9.V3.Direct
open Finset Reverse MuleLists MuleLemmas Tips
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A B R : Finset V} {q y p z a b : V} {f : Frame G A q y} {g : Frame G B p z}

theorem Shared.exclude (k : Shared f g a b) (m : Minimum G) : False := by
  obtain ⟨v,hv,vo,va⟩ := k.pick
  obtain ⟨s,hs,sv⟩ := f.cross v hv
  obtain ⟨u,hu,us,_⟩ := spare f.triangle.card_eq s s
  let R := outer f g \ {a,b}
  have sub : R ⊆ f.base := sdiff_subset.trans inter_subset_left
  have bo : b ∉ R := by simp [R]
  have zo : z ∉ R := fun h => g.off_y (mem_inter.mp (mem_sdiff.mp h).1).2
  have zt : z ∉ f.T := fun h => k.sz (f.middle h)
  have bt := disjoint_right.mp f.dis_base (mem_inter.mp k.bo).1
  have bz : b ≠ z := fun e => g.off_y (e ▸ (mem_inter.mp k.bo).2)
  have cost := deleted_neighbors m (G := G) (A := f.T ∪ {b,z}) (S := R) (z := a)
    (by
      intro x i
      refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
      intro h
      rcases mem_union.mp h with j|j
      · exact disjoint_left.mp f.dis_base j (sub i)
      simp only [mem_insert,mem_singleton] at j
      exact j.elim (fun e => bo (e ▸ i)) (fun e => zo (e ▸ i)))
    (by
      intro x i
      rcases mem_union.mp i with j|j
      · exact k.l.hit k.la _ j
      simp only [mem_insert,mem_singleton] at j
      exact j.elim (fun e => e.symm ▸ k.ab) (fun e => e.symm ▸ k.az))
  rw [card_union_of_disjoint (by simp [bt,zt]),k.l.two,card_pair bz] at cost
  have off (x) (h : x ∈ A ∪ f.B) : x ∉ R := fun i => disjoint_left.mp f.dis_wing h (sub i)
  have ne (x) (h : x ∈ A ∪ f.B) : a ≠ x :=
    fun e => disjoint_left.mp f.dis_wing h (e ▸ (mem_inter.mp k.ao).1)
  have au := ne _ (mem_union_left _ hu)
  have av := ne _ (mem_union_right _ hv)
  have as' := ne _ (mem_union_left _ hs)
  have uv : u ≠ v := fun e => disjoint_left.mp f.separate hu (e.symm ▸ hv)
  have cu := f.left_cost m hu sub
  obtain ⟨c,saved⟩ := unjoined_sum (R := R) m (off _ (mem_union_left _ hs))
    (off _ (mem_union_right _ hv)) (show a ∉ R by simp [R]) (off _ (mem_union_left _ hu))
    (fun e => disjoint_left.mp f.separate hs (e.symm ▸ hv)) au (by simp [as',av,us,uv])
    sv (fun h => k.sa u hu h.symm) (k.sa s hs) va (f.left_cost m hs sub)
    (f.right_cost m hv sub) (by omega) (by omega) (by omega)
  exact k.endgame m hs hu hv vo saved

end BK9.V3.Direct
