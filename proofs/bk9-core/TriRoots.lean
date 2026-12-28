import TriTiles

/-! A Brooks step across all the tiled components at once. -/
namespace Reopen.Door.Clear.Tri.Signed
open SimpleGraph Finset Function BK9 BK9.GallaiForest
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q R U A B : Finset V} {x y z u v i j k r : V} {L : V → Finset ℕ} {w : V → ℤ}

omit [Fintype V] in
theorem subcubic (bound : ∀ x ∈ U, degIn G U x ≤ 3)
    (free : ∀ S ⊆ U, ¬G.IsNClique 4 S) : ColOn G U 3 := by
  by_contra n
  let D := U.powerset.filter fun S => ¬ColOn G S 3
  obtain ⟨S,m,k⟩ := exists_min_image D Finset.card
    ⟨U,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),n⟩⟩
  obtain ⟨a,b⟩ := mem_filter.mp m
  have sub := mem_powerset.mp a
  have p : Crit G 3 S := by
    refine ⟨b,fun x l => by_contra fun t => ?_⟩
    exact (card_erase_lt_of_mem l).not_ge (k _ (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset ..).trans sub),t⟩))
  exact free S sub (p.clique_of_degIn_le (by decide)
    (fun x l => (degIn_mono sub x).trans (bound x (sub l))))

theorem mixedRoots (cap : Cap G) (X : Finset V) {f : V → ℕ}
    (hit : ∀ U ∈ pieces G, Tiled G U →
      (∃ x ∈ U, x ∈ X ∧ degIn G (highs G) x = 3) ∨
      (∃ x ∈ U, ¬Set.InjOn f ↑(anchors G (highs G) x)))
    (b : ∀ x ∈ highs G ∪ X, f x < 3)
    (p : ∀ x ∈ highs G ∪ X, ∀ y ∈ highs G ∪ X, G.Adj x y → f x ≠ f y) :
    G.Colorable 4 := by
  have sub : highs G ⊆ highs G ∪ X := subset_union_left
  have paint : Paint G f := ⟨fun _ l => (b _ (sub l)).trans (by decide),
    fun _ l _ m => p _ (sub l) _ (sub m)⟩
  apply finish paint
  intro U m
  by_contra bad
  have spare (y) (l : y ∈ highs G) : f y = 3 ↔ y ∈ (∅ : Finset V) := by
    simp [(b _ (sub l)).ne]
  have t := survivesOfFailure cap m (empty_subset (highs G)) spare bad
  obtain h|⟨x,l,n⟩ := hit U m (by simpa [degIn,anchors] using t.2)
  case inr =>
    exact n ((available (f := f) cap m l).2 (le_of_not_gt fun lt =>
      bad (listCol_of_surplus (allBalanced m).conn (fun _ j => (available cap m j).1) l lt)))
  obtain ⟨x,l,a,d⟩ := h
  have k := (splitDegree m l).1
  have n : G.degree x ≠ 5 := fun e => (mem_sdiff.mp (splitDegree m l).2).2
    (mem_filter.mpr ⟨mem_univ _,e⟩)
  have mx := mem_union_right (highs G) a
  have h := b x mx
  have extra : ({3,f x} : Finset ℕ) ⊆ lists G f x := by
    apply insert_subset
    · refine mem_sdiff.mpr ⟨mem_range.mpr (by decide),?_⟩
      intro o
      obtain ⟨y,i,e⟩ := mem_image.mp o
      exact (b _ (sub (mem_anchors.mp i).1)).ne e
    apply singleton_subset_iff.mpr
    refine mem_sdiff.mpr ⟨mem_range.mpr (by omega),?_⟩
    intro o
    obtain ⟨y,i,e⟩ := mem_image.mp o
    exact p _ mx _ (sub (mem_anchors.mp i).1) (mem_anchors.mp i).2 e.symm
  have two := card_le_card extra
  rw [card_pair h.ne.symm] at two
  have := cap x
  exact bad (listCol_of_surplus (allBalanced m).conn (fun _ j => (available cap m j).1)
    l (by omega))

/-- A tiled component can use a distinguished low with three high
neighbors. The auxiliary coloring need not extend on that low. -/
theorem rootColor (cap : Cap G) (X : Finset V)
    (hit : ∀ U ∈ pieces G, Tiled G U → ∃ x ∈ U, x ∈ X ∧ degIn G (highs G) x = 3)
    (sol : ColOn G (highs G ∪ X) 3) : G.Colorable 4 := by
  obtain ⟨f,b,p⟩ := sol
  exact mixedRoots cap X (fun U m t => .inl (hit U m t)) b p

theorem roots (cap : Cap G) (cov : ∀ x, G.degree x = 5 → ∃ Q, x ∈ Q ∧ Triple G Q)
    (X : Finset V) (lo : X ⊆ bottom G)
    (hit : ∀ U ∈ pieces G, Tiled G U → ∃ x ∈ U, x ∈ X)
    (three : ∀ x ∈ X, degIn G (highs G) x = 3)
    (ind : ∀ x ∈ X, ∀ y ∈ X, ¬G.Adj x y)
    (once : ∀ y ∈ highs G, degIn G X y ≤ 1)
    (no : ∀ Q, Triple G Q → ∀ x ∈ X, ¬Common G Q x) : G.Colorable 4 := by
  apply rootColor cap X
  · intro U m t
    obtain ⟨x,l,a⟩ := hit U m t
    exact ⟨x,l,a,three x a⟩
  have sep : Disjoint (highs G) X := Finset.disjoint_left.mpr fun _ k s =>
    (mem_sdiff.mp (lo s)).2 k
  apply subcubic
  · intro x m
    rw [degIn_union sep]
    rcases mem_union.mp m with h|l
    · obtain ⟨Q,i,T⟩ := cov _ (mem_filter.mp h).2
      have sub : anchors G (highs G) x ⊆ Q.erase x := by
        intro y a
        obtain ⟨b,e⟩ := mem_anchors.mp a
        exact mem_erase.mpr ⟨e.ne.symm,T.closed _ i _ (mem_filter.mp b).2 e⟩
      have := card_le_card sub
      rw [card_erase_of_mem i,T.size] at this
      have := once _ h
      unfold degIn at *
      omega
    have empty : anchors G X x = ∅ := eq_empty_iff_forall_notMem.mpr fun y a =>
      ind _ l _ (mem_anchors.mp a).1 (mem_anchors.mp a).2
    rw [three _ l,degIn,empty,card_empty]
  intro S sub k
  have high : ∃ x ∈ S, x ∈ highs G := by
    by_contra! none
    have small : #S ≤ 1 := card_le_one.mpr fun x m y l => by_contra fun d =>
      ind _ ((mem_union.mp (sub m)).resolve_left (none x m))
        _ ((mem_union.mp (sub l)).resolve_left (none y l)) (k.1 m l d)
    rw [k.2] at small
    omega
  obtain ⟨x,m,h⟩ := high
  obtain ⟨Q,i,T⟩ := cov _ (mem_filter.mp h).2
  have into (y) (l : y ∈ S) (b : y ∈ highs G) : y ∈ Q := by
    by_cases d : x = y
    · exact d ▸ i
    exact T.closed _ i _ (mem_filter.mp b).2 (k.1 m l d)
  obtain ⟨z,l,n⟩ := exists_mem_notMem_of_card_lt_card
    (show #Q < #S by rw [T.size,k.2]; decide)
  have a := (mem_union.mp (sub l)).resolve_left (fun b => n (into z l b))
  have eq : S.erase z = Q := by
    apply eq_of_subset_of_card_le _ (by rw [T.size,card_erase_of_mem l,k.2])
    intro y b
    obtain ⟨d,r⟩ := mem_erase.mp b
    exact into _ r ((mem_union.mp (sub r)).resolve_right fun w => ind _ w _ a (k.1 r l d))
  apply no _ T _ a
  refine ⟨n,fun y b => ?_⟩
  rw [← eq] at b
  exact k.1 (mem_erase.mp b).2 l (mem_erase.mp b).1

end Reopen.Door.Clear.Tri.Signed
