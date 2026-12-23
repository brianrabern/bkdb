import DirectExterior

/-! # XIV §3. The unequal exterior pairs on an original nine. -/
namespace BK9.V3.Direct.Frame
open Finset Reverse MuleLists MuleLemmas Tips
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A L : Finset V} {q y : V} (f : Frame G A q y)

theorem unequal_nine (m : Minimum G) (diff : f.E q ≠ f.E f.w)
    (n : L.card = 4) (cl : CliqueOn G L) (lo : L ⊆ f.base) (eq : f.E q ⊆ L)
    (contacts : ∀ u ∈ L, G.Adj q u ∨ G.Adj y u) : False := by
  obtain ⟨s,hs,v,hv,miss⟩ := f.basic
  have so : s ∉ f.base := disjoint_left.mp f.dis_wing (mem_union_left _ hs)
  have vo : v ∉ f.base := disjoint_left.mp f.dis_wing (mem_union_right _ hv)
  obtain ⟨c,hc,same⟩ := merge_pair m.childMinimal so vo
    (fun e => disjoint_left.mp f.separate hs (e.symm ▸ hv)) miss (nb_pair_le.trans (by
      have := f.left_cost m hs (Subset.refl _)
      have := f.right_cost m hv (Subset.refl _)
      omega))
  let D := f.test s v
  let R := D \ L
  have dl : L ⊆ D := lo.trans subset_union_left
  have dr : R ∪ L = D := sdiff_union_of_subset dl
  have out : f.E f.w ⊆ R := by
    intro b bi
    refine mem_sdiff.mpr ⟨mem_union_left _ (f.ext_base f.other bi),?_⟩
    intro bl
    obtain ⟨a,ai⟩ := card_pos.mp (show 0 < (f.E q).card by rw [f.pair q f.tip]; decide)
    have ⟨dis,no⟩ := f.exterior m diff
    exact no a ai b bi (cl _ (eq ai) _ bl (fun e => disjoint_left.mp dis ai (e.symm ▸ bi)))
  have bound : ∀ u ∈ L, 3 ≤ (options G R c u).card := by
    intro u i
    obtain ⟨x,xo,ux⟩ : ∃ x ∉ D, G.Adj u x := by
      rcases contacts u i with h | h
      · exact ⟨q,disjoint_left.mp (f.keep hs hv).1 f.tip,h.symm⟩
      exact ⟨y,by simp [D,test,f.off_y,show y ≠ s from fun e => f.yA (e ▸ hs),
        show y ≠ v from fun e => f.yB (e ▸ hv)],h.symm⟩
    have xL : x ∉ L := fun j => xo (dl j)
    let X := insert x (L.erase u)
    have b := deleted_neighbors m (A := X) (S := R) (z := u) (by
      intro t j
      refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
      intro k
      rcases mem_insert.mp k with rfl | k
      · exact xo (mem_sdiff.mp j).1
      exact (mem_sdiff.mp j).2 (mem_erase.mp k).2) (by
        intro t j
        rcases mem_insert.mp j with rfl | k
        · exact ux
        exact cl _ i _ (mem_erase.mp k).2 (mem_erase.mp k).1.symm)
    have nx : X.card = 4 := by
      unfold X
      rw [card_insert_of_notMem (by simp [xL]),card_erase_of_mem i,n]
    have := card_seen_le (G := G) c R u
    have l := le_card_sdiff (seen G c R u) (range 8)
    rw [card_range] at l
    unfold options
    omega
  have g : Good G c (R ∪ L) := by rw [dr]; exact hc
  obtain ⟨a,ai,b,bi,ne⟩ := one_lt_card.mp (show 1 < (f.E q).card by
    rw [f.pair _ f.tip]; decide)
  apply change_pair g disjoint_sdiff n cl bound (P := (f.E f.w).image c)
    (card_image_le.trans (f.pair _ f.other).le) (eq ai) (eq bi) ne
  intro d old good
  rw [dr] at good
  have ds := old s (mem_sdiff.mpr ⟨by simp [D,test],fun i => so (lo i)⟩)
  have dv := old v (mem_sdiff.mpr ⟨by simp [D,test],fun i => vo (lo i)⟩)
  have we : (f.E f.w).image d = (f.E f.w).image c := image_congr fun _ j => old _ (out j)
  rw [← we,(f.palette m hs hv good (by rw [ds,dv,same])).1]
  exact ⟨mem_image_of_mem d ai,mem_image_of_mem d bi⟩

end BK9.V3.Direct.Frame
