import CommonPassage

/-! # Each split candidate meets both shores of every other split -/
namespace ThreeEdges.Boundary.Links
open Function Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest Relation
open ThreeEdges.Support BK9.V3.Partition ThreeEdges.Palette
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D S R A : Finset V} {c : V → ℕ} {a b m : ℕ} {x y z : V}

structure Divide (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V) (x : V)
    (A : Finset V) : Prop where
  sub : A ⊆ R
  sep : ∀ y ∈ A, ∀ z ∈ R \ A, ¬G.Adj y z
  left : degIn G A x ≤ 3
  right : degIn G (R \ A) x ≤ 3
  cap : degIn G R x ≤ 5

theorem Divide.reverse (h : Divide G R x A) : Divide G R x (R \ A) := by
  have eq : R \ (R \ A) = A := by
    ext w
    simp only [mem_sdiff]
    have := @h.sub w
    tauto
  refine ⟨sdiff_subset,?_,h.right,by rw [eq]; exact h.left,h.cap⟩
  rw [eq]
  exact fun _ i _ j e => h.sep _ j _ i e.symm

theorem Divide.small (h : Divide G R x A) :
    degIn G A x ≤ 2 ∨ degIn G (R \ A) x ≤ 2 := by
  have q := degIn_union (G := G) (disjoint_sdiff (s := A) (t := R)) x
  rw [union_sdiff_of_subset h.sub] at q
  have := h.cap
  omega


/-- The two components each meet every split candidate. Every admissible
cut of any of them separates the same two components. -/
theorem across (paint : ColOn G S 4)
    (sub : D ⊆ S) (cap : ∀ z ∈ D, degIn G S z ≤ 4) (conn : ConnOn G D) (ne : D.Nonempty) :
    ∃ E : Finset (Finset V), ∀ x, Blocked G S D x →
      ∀ A, Divide G (S \ D) x A →
        (∀ C ∈ E, Component G (S \ D) C ∧ ∃ y ∈ C, G.Adj x y) ∧
        ∃ U ∈ E, ∃ W ∈ E, U ⊆ A ∧ W ⊆ (S \ D) \ A ∧ E = {U,W} := by
  obtain ⟨c,hc,ok⟩ := paint
  have col : FourOn G S c := ⟨hc,ok⟩
  obtain ⟨m,hm,E,all⟩ := common_pair col sub cap conn ne
  let R := S \ D
  refine ⟨E,fun x i A h => ?_⟩
  have right (T) (g : Divide G R x T) (small : degIn G (R \ T) x ≤ 2) :
      (∀ C ∈ E, Component G R C ∧ ∃ y ∈ C, G.Adj x y) ∧
      ∃ U ∈ E, ∃ W ∈ E, U ⊆ T ∧ W ⊆ R \ T ∧ E = {U,W} := by
    obtain ⟨U,l,f,eq⟩ := shrink col sub cap conn ne i g.sep g.left small
    obtain ⟨tr,W,w,diff,k,z,j,e,_⟩ := all _ i U f
    have hit : ∃ y ∈ U, G.Adj x y := by
      have n : ((anchors G U x).image c).Nonempty := by
        rw [tr]
        exact card_pos.mp (by rw [card_erase_of_mem (mem_range.mpr hm),card_range]; decide)
      obtain ⟨y,a⟩ := n.of_image
      exact ⟨y,mem_anchors.mp a⟩
    have outside : z ∉ T := by
      intro a
      have b := mem_anchors.mp (eq.le (mem_anchors.mpr ⟨a,e⟩))
      exact diff (f.comp.unique w b.1 j)
    have away (y) (path : Reach G W z y) : y ∈ R \ T := by
      induction path with
      | refl => exact mem_sdiff.mpr ⟨w.sub j,outside⟩
      | tail _ edge ih => exact mem_sdiff.mpr ⟨w.sub edge.2,fun n => g.sep _ n _ ih edge.1.symm⟩
    rw [k]
    refine ⟨?_,U,by simp,W,by simp,l,fun y t => away y (w.conn _ j _ t),rfl⟩
    intro C a
    simp only [mem_insert,mem_singleton] at a
    rcases a with rfl|rfl
    · exact ⟨f.comp,hit⟩
    exact ⟨w,z,j,e⟩
  rcases h.small with small|small
  · have eq : R \ (R \ A) = A := by
      ext w
      simp only [mem_sdiff]
      have := @h.sub w
      tauto
    obtain ⟨q,U,u,W,w,l,d,k⟩ := right _ h.reverse (by rwa [eq])
    rw [eq] at d
    exact ⟨q,W,w,U,u,d,l,k.trans (pair_comm ..)⟩
  exact right A h small

#print axioms across
end ThreeEdges.Boundary.Links
