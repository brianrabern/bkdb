import PassageCut

/-! # Four neighbours together, or three plus one on one universal pair -/
namespace ThreeEdges.Boundary.Links
open Function Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest Relation
open ThreeEdges.Support BK9.V3.Partition ThreeEdges.Palette
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D S R A : Finset V} {c : V → ℕ} {a b m : ℕ} {x y z : V}

theorem four_or_slot (paint : ColOn G S 4)
    (sub : D ⊆ S) (cap : ∀ z ∈ D, degIn G S z ≤ 4) (conn : ConnOn G D) (ne : D.Nonempty)
    (hx : Blocked G S D x) (five : degIn G (S \ D) x ≤ 5) :
    (∃ U, Component G (S \ D) U ∧ 4 ≤ degIn G U x) ∨
    ∃ U, Slot G (S \ D) x U ∧ degIn G U x = 3 := by
  obtain ⟨c,hc,ok⟩ := paint
  obtain ⟨t,k,h⟩ := together_blocked (show FourOn G S c from ⟨hc,ok⟩) sub cap
  have full : Component G D D := ⟨Subset.rfl,ne,conn,fun _ _ _ a _ => a⟩
  obtain ⟨U,q,l⟩ := h x hx
  have inc : (range 4).erase (t D) ⊆ (anchors G U x).image c := by
    intro a i
    obtain ⟨n,j⟩ := mem_erase.mp i
    apply l a (mem_range.mp j)
    intro C f
    obtain ⟨z,m⟩ := f.nonempty
    rw [f.unique full m (f.sub m)]
    exact n.symm
  have bound : ((range 4).erase (t D)).card ≤ degIn G U x :=
    (card_le_card inc).trans card_image_le
  rw [card_erase_of_mem (mem_range.mpr (k D full)),card_range] at bound
  by_cases four : 4 ≤ degIn G U x
  · exact .inl ⟨U,q,four⟩
  have eq := degIn_union (G := G) (disjoint_sdiff (s := U) (t := S \ D)) x
  rw [union_sdiff_of_subset q.sub] at eq
  exact .inr ⟨U,⟨q,by omega,by omega⟩,by omega⟩

/-- The distinguished pair can be chosen before the blocked additions.
When none split, the value of E is immaterial. -/
theorem four_neighbours (paint : ColOn G S 4)
    (sub : D ⊆ S) (cap : ∀ z ∈ D, degIn G S z ≤ 4) (conn : ConnOn G D) (ne : D.Nonempty) :
    ∃ E : Finset (Finset V), ∀ x, Blocked G S D x → degIn G (S \ D) x ≤ 5 →
      (∃ U, Component G (S \ D) U ∧ 4 ≤ degIn G U x) ∨
      ∃ U W, Component G (S \ D) U ∧ Component G (S \ D) W ∧ U ≠ W ∧
        E = {U,W} ∧ degIn G U x = 3 ∧ 0 < degIn G W x := by
  obtain ⟨c,hc,ok⟩ := paint
  obtain ⟨_,_,E,pair⟩ := common_pair (show FourOn G S c from ⟨hc,ok⟩) sub cap conn ne
  refine ⟨E,fun x hx five => ?_⟩
  rcases four_or_slot ⟨c,hc,ok⟩ sub cap conn ne hx five with h|⟨U,g,k⟩
  · exact .inl h
  obtain ⟨W,w,diff,e,z,i,edge,_⟩ := (pair x hx U g).2
  exact .inr ⟨U,W,g.comp,w,diff,e,k,degIn_pos_iff.mpr ⟨z,i,edge⟩⟩

#print axioms four_neighbours
end ThreeEdges.Boundary.Links
