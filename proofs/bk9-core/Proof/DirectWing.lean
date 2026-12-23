import DirectRoutes

/-! # XIV §4. Joined prescriptions whenever the last centre is on a six. -/
namespace BK9.V3.Direct
open Finset Reverse MuleLists MuleLemmas Tips
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A B R D : Finset V} {q y p z a b s v u : V} {f : Frame G A q y} {g : Frame G B p z}

omit [Fintype V] [DecidableRel G.Adj] in
theorem Wing.six (w : Wing f b) : G.IsNClique 6 (insert b (f.T ∪ f.B)) :=
  f.five.insert (fun _ i => (mem_union.mp i).elim (w.twin.hit w.ext _) (w.hit _))

theorem Wing.no_cross (w : Wing f b) (m : Minimum G) (i : s ∈ A) (k : v ∈ f.B) :
    ¬ G.Adj s v := by
  have bo : b ∉ A := fun j =>
    disjoint_left.mp f.dis_wing (mem_union_left _ j) (f.ext_base f.tip w.ext)
  have h : (f.T ∪ A) ∩ insert b (f.T ∪ f.B) = f.T := by
    ext x
    simp only [mem_inter,mem_union,mem_insert]
    have e : x ∈ A → x ∉ f.B := fun l => disjoint_left.mp f.separate l
    grind
  exact (edge_wings m w.twin.left w.six (by rw [h,w.twin.two])).1 _
    (mem_sdiff.mpr ⟨mem_union_right _ i,fun j => disjoint_right.mp f.apart
      (mem_union_left _ i) (h ▸ mem_inter.mpr ⟨mem_union_right _ i,j⟩)⟩)
    _ (mem_sdiff.mpr ⟨mem_insert_of_mem (mem_union_right _ k),fun j => disjoint_right.mp f.apart
      (mem_union_right _ k) (h ▸ mem_inter.mpr ⟨j,mem_insert_of_mem (mem_union_right _ k)⟩)⟩)

theorem Wing.cheap (w : Wing f b) (m : Minimum G) (i : v ∈ f.B)
    (sub : R ⊆ f.base) (off : b ∉ R) : degIn G R v ≤ 4 := by
  let X := insert b (f.T ∪ f.B)
  have vi : v ∈ X := mem_insert_of_mem (mem_union_right _ i)
  have sz : X.card = 6 := w.six.card_eq
  have cap := deleted_neighbors m (G := G) (S := R) (z := v) (A := X.erase v)
    (by
      intro u j
      refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
      intro k
      have h := (mem_insert.mp (mem_erase.mp k).2).resolve_left (fun e => off (e ▸ j))
      exact (mem_sdiff.mp (sub j)).2 (mem_insert_of_mem
        (mem_union.mpr ((mem_union.mp h).imp id (mem_union_right _)))))
    (fun _ k => w.six.isClique vi (mem_erase.mp k).2 (mem_erase.mp k).1.symm)
  rw [card_erase_of_mem vi,sz] at cap
  omega

theorem Wing.joined (w : Wing f b) (m : Minimum G) (dis : Disjoint f.block g.block)
    (sub : f.E q ⊆ outer f g) : Prepared f g (f.E q) := by
  let D := f.E q
  let R := outer f g \ D
  have cap (v) (i : v ∈ f.B) := w.cheap m i (window_sub dis D)
    (window_off f g (sub w.ext) w.ext)
  have le : R ⊆ f.base := sdiff_subset.trans inter_subset_left
  obtain ⟨s,hs,v,hv,t,ht,u,hu,st,vu,sec⟩ := f.joined_choice m le w.twin.three
    (fun _ i => (degIn_mono subset_union_left _).trans (cap _ i))
  have tv : t ≠ v := fun e => disjoint_left.mp f.separate ht (e.symm ▸ hv)
  have us : u ≠ s := fun e => disjoint_left.mp f.separate hs (e ▸ hu)
  have d : Double f true s v t u :=
    ⟨hs,hv,w.no_cross m hs hv,w.no_cross m ht hu,by simp [st.symm,tv,us,vu.symm],
      .inl ⟨rfl,ht,hu⟩⟩
  have cost (s) (i : s ∈ A) (v) (j : v ∈ f.B) : Cost G (window f g D) true s v := by
    have x := f.left_cost m i (window_sub dis D)
    have y := cap _ j
    exact ⟨by omega,by omega,by change _ + 1 ≤ 9; omega⟩
  exact d.prepare m dis sub (Subset.refl _) (by simp) (.inl ⟨ht,rfl⟩)
    (cost _ hs _ hv) (cost _ ht _ hu)
    (fun _ K k h => sec _ k (h _ (mem_insert_self ..)) (h _ (by simp [pairs])))
    False (fun k => k.elim)

end BK9.V3.Direct
