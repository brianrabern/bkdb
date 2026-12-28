import TriSpacing

/-! Color whole triangles first. When only independent vertices lose
colors, a nontrivial blocked component needs two singleton lists. -/
namespace Reopen.Door.Clear.Tri.Signed
open SimpleGraph Finset Function BK9 BK9.GallaiForest
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q R U A B : Finset V} {x y z u v i j k r : V} {L : V → Finset ℕ} {w : V → ℤ}


variable {D E : Finset V}

omit [Fintype V] in
theorem forcedLeaf {k : ℕ} (hk : 3 ≤ k)
    (free : ∀ S ⊆ D, CliqueOn G S → #S ≤ k)
    (ind : ∀ x ∈ D, #(L x) < k → ∀ y ∈ D, #(L y) < k → ¬G.Adj x y)
    (tight : ∀ x ∈ D, degIn G D x = #(L x))
    (ga : GallaiOn G D) (P : EndBlock G D B v) :
    ∃ x ∈ B, x ≠ v ∧ #(L x) = 1 := by
  have small (x) (m : x ∈ B) (d : x ≠ v) : #(L x) < k := by
    rw [← tight x (P.subset m),P.degIn_eq m d]
    rcases P.clique_or_oddCycle ga with c|o
    · have := free B P.subset c
      have := c.degIn_add_one m
      omega
    rw [o.2.2.2 _ m]
    omega
  obtain ⟨x,m,n⟩ := exists_mem_notMem_of_card_lt_card
    (show #({v} : Finset V) < #B by rw [card_singleton]; exact P.two_le)
  have d : x ≠ v := fun e => n (mem_singleton.mpr e)
  refine ⟨x,m,d,?_⟩
  rw [← tight x (P.subset m),P.degIn_eq m d]
  have upper : anchors G B x ⊆ {v} := by
    intro y h
    obtain ⟨l,e⟩ := mem_anchors.mp h
    exact mem_singleton.mpr (by_contra fun a =>
      ind _ (P.subset m) (small x m d) _ (P.subset l) (small y l a) e)
  have lower : 0 < degIn G B x := by
    rcases P.clique_or_oddCycle ga with c|o
    · have := c.degIn_add_one m
      have := P.two_le
      omega
    rw [o.2.2.2 _ m]
    decide
  have := card_le_card upper
  rw [card_singleton] at this
  unfold degIn at *
  omega

omit [Fintype V] in
theorem twoLeaves {k : ℕ} (hk : 3 ≤ k) (conn : ConnOn G D) (ne : D.Nonempty)
    (free : ∀ S ⊆ D, CliqueOn G S → #S ≤ k)
    (ind : ∀ x ∈ D, #(L x) < k → ∀ y ∈ D, #(L y) < k → ¬G.Adj x y)
    (sz : ∀ x ∈ D, degIn G D x ≤ #(L x))
    (pos : ∀ x ∈ D, 0 < #(L x)) (bad : ¬ListCol G D L) :
    ∃ x ∈ D, #(L x) = 1 ∧ ∃ y ∈ D, #(L y) = 1 ∧ x ≠ y := by
  have tight (x) (m : x ∈ D) : degIn G D x = #(L x) :=
    le_antisymm (sz _ m) (le_of_not_gt fun h => bad (listCol_of_surplus conn sz m h))
  have ga : GallaiOn G D := by
    intro S sub t
    by_contra! n
    have a : S.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      subst S
      exact n.1 (by simp [CliqueOn])
    obtain ⟨g,u,v⟩ := listCol_sdiff conn sub a sz
    exact bad (glue u v (listCol_of_twoConn t n.1 n.2
      (fun _ h => card_left sub g (sz _ (sub h)))))
  by_cases b : TwoConnOn G D
  · obtain ⟨x,m⟩ := ne
    obtain ⟨y,h,e⟩ := degIn_pos_iff.mp (show 0 < degIn G D x by rw [tight x m]; exact pos x m)
    have small (z) (l : z ∈ D) : #(L z) < k := by
      rw [← tight z l]
      rcases ga _ (Subset.refl _) b with c|o
      · have := free _ (Subset.refl _) c
        have := c.degIn_add_one l
        omega
      rw [o.2.2.2 z l]
      omega
    exact (ind x m (small x m) y h (small y h) e).elim
  obtain ⟨_,_,_,_,p,q,r⟩ := exists_two_endBlocks conn b
  obtain ⟨x,m,d,a⟩ := forcedLeaf hk free ind tight ga p
  obtain ⟨y,l,f,c⟩ := forcedLeaf hk free ind tight ga q
  exact ⟨x,p.subset m,a,y,q.subset l,c,(r _ m d _ l f).1⟩


/-- For any component with two vertices seeing at least two precolored
neighbors each, it is enough that *some* vertex sees a color twice. -/
def Paid (G : SimpleGraph V) [DecidableRel G.Adj] (D E : Finset V) (f : V → ℕ) :=
  ∀ C ∈ D.image (region G D),
    (∃ x ∈ C, 2 ≤ degIn G E x ∧ ∃ y ∈ C, 2 ≤ degIn G E y ∧ x ≠ y) →
      ∃ z ∈ C, ¬Set.InjOn f ↑(anchors G E z)

theorem extendBoundary (sub : D ⊆ U) {f : V → ℕ}
    (c : ∀ x ∈ U \ D, f x < 3) (p : ∀ x ∈ U \ D, ∀ y ∈ U \ D, G.Adj x y → f x ≠ f y)
    (cap : ∀ x ∈ D, degIn G U x ≤ 3)
    (free : ∀ S ⊆ D, CliqueOn G S → #S ≤ 3)
    (ind : ∀ x ∈ D, 0 < degIn G (U \ D) x →
      ∀ y ∈ D, 0 < degIn G (U \ D) y → ¬G.Adj x y)
    (few : ∀ x ∈ D, #((anchors G (U \ D) x).image f) ≤ 2)
    (pay : Paid G D (U \ D) f) :
    ∃ g : V → ℕ, (∀ x ∈ U, g x < 3) ∧
      (∀ x ∈ U, ∀ y ∈ U, G.Adj x y → g x ≠ g y) ∧ ∀ x ∈ U \ D, g x = f x := by
  let M := left G U D (fun _ => range 3) f
  suffices t : ListCol G D M by
    obtain ⟨g,b,h⟩ := t
    have cross (x) (m : x ∈ D) (y) (l : y ∈ U \ D) (e : G.Adj x y) : g x ≠ f y :=
      fun eq => (mem_sdiff.mp (b _ m)).2 (mem_image.mpr ⟨y,mem_anchors.mpr ⟨l,e⟩,eq.symm⟩)
    refine ⟨switch D f g,?_,?_,fun _ m => ite_eq_right (mem_sdiff.mp m).2⟩
    · intro x m
      unfold switch
      split
      next l => exact mem_range.mp (mem_sdiff.mp (b _ l)).1
      next l => exact c x (mem_sdiff.mpr ⟨m,l⟩)
    intro x m y l e
    unfold switch
    split_ifs with u v v
    · exact h x u y v e
    · exact cross x u y (mem_sdiff.mpr ⟨l,v⟩) e
    · exact (cross y v x (mem_sdiff.mpr ⟨m,u⟩) e.symm).symm
    exact p x (mem_sdiff.mpr ⟨m,u⟩) y (mem_sdiff.mpr ⟨l,v⟩) e
  apply byRegion
  intro C m
  have mem := m
  obtain ⟨r,mr,rfl⟩ := mem_image.mp m
  have a := regionSub (G := G) mr
  have sz (x) (l : x ∈ region G D r) : degIn G (region G D r) x ≤ #(M x) := by
    rw [regionEq mr l]
    exact card_left sub f (by simpa using cap _ (a l) : degIn G U x ≤ #((fun _ : V => range 3) x))
  have lower (x) : 3 - #((anchors G (U \ D) x).image f) ≤ #(M x) := by
    simpa [M,left] using le_card_sdiff ((anchors G (U \ D) x).image f) (range 3)
  have add (x) : 3 ≤ #(M x) + degIn G (U \ D) x := by
    have := lower x
    have := card_image_le (s := anchors G (U \ D) x) (f := f)
    unfold degIn
    omega
  by_contra bad
  obtain ⟨x,h,i,y,j,k,d⟩ := twoLeaves (by decide : 3 ≤ 3) (linked mr)
    ⟨r,inRegion.mpr .refl⟩ (fun S s => free S (s.trans a))
    (fun x l b y n q => ind x (a l) (by have := add x; omega)
      y (a n) (by have := add y; omega)) sz
    (fun x l => by have := few x (a l); have := lower x; omega) bad
  obtain ⟨z,l,n⟩ := pay _ mem ⟨x,h,by have := add x; omega,y,j,by have := add y; omega,d⟩
  have eq := degIn_union (G := G) (disjoint_sdiff (s := D) (t := U)) z
  rw [union_sdiff_of_subset sub,← regionEq mr l] at eq
  have b := cap _ (a l)
  have lt := lt_of_le_of_ne (card_image_le (s := anchors G (U \ D) z) (f := f)) (fun e => n (card_image_iff.mp e))
  have lo := lower z
  apply bad
  apply listCol_of_surplus (linked mr) sz l
  unfold degIn at *
  omega

theorem boundary (sub : D ⊆ U) {f : V → ℕ}
    (c : ∀ x ∈ U \ D, f x < 3) (p : ∀ x ∈ U \ D, ∀ y ∈ U \ D, G.Adj x y → f x ≠ f y)
    (cap : ∀ x ∈ D, degIn G U x ≤ 3)
    (free : ∀ S ⊆ D, CliqueOn G S → #S ≤ 3)
    (ind : ∀ x ∈ D, 0 < degIn G (U \ D) x →
      ∀ y ∈ D, 0 < degIn G (U \ D) y → ¬G.Adj x y)
    (few : ∀ x ∈ D, #((anchors G (U \ D) x).image f) ≤ 2)
    (pay : Paid G D (U \ D) f) : ColOn G U 3 := by
  obtain ⟨g,b,h,_⟩ := extendBoundary sub c p cap free ind few pay
  exact ⟨g,b,h⟩

theorem clusterRoots (cap : Cap G) (X : Finset V)
    (hit : ∀ C ∈ pieces G, Tiled G C → ∃ x ∈ C, x ∈ X ∧ degIn G (highs G) x = 3)
    (sub : D ⊆ highs G ∪ X) {f : V → ℕ}
    (c : ∀ x ∈ (highs G ∪ X) \ D, f x < 3)
    (p : ∀ x ∈ (highs G ∪ X) \ D, ∀ y ∈ (highs G ∪ X) \ D, G.Adj x y → f x ≠ f y)
    (bound : ∀ x ∈ D, degIn G (highs G ∪ X) x ≤ 3)
    (free : ∀ S ⊆ D, CliqueOn G S → #S ≤ 3)
    (ind : ∀ x ∈ D, 0 < degIn G ((highs G ∪ X) \ D) x →
      ∀ y ∈ D, 0 < degIn G ((highs G ∪ X) \ D) y → ¬G.Adj x y)
    (few : ∀ x ∈ D, #((anchors G ((highs G ∪ X) \ D) x).image f) ≤ 2)
    (pay : Paid G D ((highs G ∪ X) \ D) f) : G.Colorable 4 :=
  rootColor cap X hit (boundary sub c p bound free ind few pay)

end Reopen.Door.Clear.Tri.Signed
