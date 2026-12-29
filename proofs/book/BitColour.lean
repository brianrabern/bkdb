import BitRows

/-! # Colouring disjoint high triangles with two-connected pieces below -/
namespace ThreeEdges.Bits
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest ThreeEdges.Fours
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S L H D : Finset V}

def number (u : Colour) := 2 * u.1.toNat + u.2.toNat
theorem bound : ∀ u, number u < 4 := by decide
theorem inj : Function.Injective number := by
  unfold Function.Injective
  decide

omit [DecidableEq V] in
theorem initial (two : ∀ x ∈ H, degIn G H x ≤ 2) : ∃ c, Good G H c := by
  classical
  have small (x) (i : x ∈ H) : degIn G H x < (range 4).card := by
    rw [card_range]; exact lt_of_le_of_lt (two x i) (by decide)
  obtain ⟨c,h,p⟩ := listCol_of_reach_surplus (G := G) H (fun _ => range 4)
    (fun x i => (small x i).le) (fun x i => ⟨x,i,small x i,.refl⟩)
  let f := fun x => (decide (2 ≤ c x),decide (c x % 2 = 1))
  have eq (x) (i : x ∈ H) : number (f x) = c x := by
    have z := mem_range.mp (h x i)
    unfold f number
    generalize c x = m at z ⊢
    interval_cases m <;> decide
  refine ⟨f,fun x a y b e k => p _ a _ b e ?_⟩
  rw [← eq x a,← eq y b,k]

theorem blocked (ls : L ⊆ lo G S) (comp : Component G L D) (two : TwoConnOn G D)
    (c : V → Colour) (no : ¬ListCol G D (residual G S L (number ∘ c))) :
    Pattern G (S \ L) D c := by
  have enough (v) (i : v ∈ D) : degIn G D v ≤ (residual G S L (number ∘ c) v).card := by
    rw [comp.degree i]
    exact residual_degree ls _ v (comp.sub i)
  obtain ⟨W,eq⟩ := lists_equal two comp.nonempty enough no
  have same (v) (i : v ∈ D) :
      (anchors G (S \ L) v).image (number ∘ c) = range 4 \ W := by
    rw [← (eq v i).1]
    exact (Finset.sdiff_sdiff_eq_self (image_subset_iff.mpr
      (fun z _ => mem_range.mpr (bound (c z))))).symm
  constructor
  · intro v i x h y k e
    have unique : Set.InjOn (number ∘ c) ↑(anchors G (S \ L) v) := by
      by_contra n
      have strict := residual_surplus ls (comp.sub i) n
      rw [(eq v i).1,← comp.degree i,(eq v i).2] at strict
      exact (lt_irrefl _ strict)
    exact unique h k (congrArg number e)
  intro v i w j
  have p := (same v i).trans (same w j).symm
  rw [← image_image,← image_image] at p
  exact image_injective inj p

noncomputable def offers (G : SimpleGraph V) [DecidableRel G.Adj] (H D : Finset V) :=
  (ports G H D).filter (Usable G H D)

variable [Fintype V]

theorem contact_sum (x : V) : ∑ t : Row G L, degIn G t.val x ≤ degIn G L x := by
  classical
  let R := Row G L
  let N := fun t : R => anchors G t.val x
  have dis : (↑(univ : Finset R) : Set R).PairwiseDisjoint N := by
    intro d _ e _ ne
    exact disjoint_left.mpr fun i h k => ne (Subtype.ext
      (d.property.unique e.property (mem_anchors.mp h).1 (mem_anchors.mp k).1))
  have sub : univ.biUnion N ⊆ anchors G L x := by
    intro v h
    obtain ⟨d,_,k⟩ := mem_biUnion.mp h
    exact mem_anchors.mpr ⟨d.property.sub (mem_anchors.mp k).1,(mem_anchors.mp k).2⟩
  have card := card_le_card sub
  rw [card_biUnion dis] at card
  exact card

theorem ordered (ls : L ⊆ lo G S)
    (two : ∀ x ∈ S \ L, degIn G (S \ L) x ≤ 2)
    (join : ∀ x ∈ S \ L, ∀ y ∈ S \ L, ∀ z ∈ S \ L, x ≠ y → G.Adj x z → G.Adj y z → G.Adj x y)
    (three : ∀ x ∈ S \ L, degIn G L x ≤ 3)
    (w : Finset V → V → ℕ)
    (support : ∀ D, Component G L D → ∀ x, 0 < w D x → x ∈ offers G (S \ L) D)
    (load : ∀ x ∈ S \ L, ∑ d : Row G L, w d.val x ≤ 6)
    (p : Row G L → ℕ)
    (pair : ∀ x ∈ S \ L, ∀ y ∈ S \ L, G.Adj x y → ∀ d e : Row G L,
      0 < w d.val x → 0 < w e.val y → w d.val x + w e.val y ≤ 6 ∨
        Down (fun r => ports G (S \ L) r.val) p x d ∨ Down (fun r => ports G (S \ L) r.val) p y e)
    (loss : Finset V → ℕ)
    (small : (∑ t : Row G L, loss t.val) ≤ 11)
    (pieces : ∀ D, Component G L D → TwoConnOn G D ∧ 12 ≤ (∑ x ∈ S \ L, w D x) + loss D) :
    ColOn G S 4 := by
  classical
  let U := S \ L
  let R := Row G L
  have fr : Frame G U := ⟨initial two,two,join⟩
  have count (x) (a : x ∈ U) : (univ.filter fun t : R => x ∈ ports G U t.val).card ≤ 3 := by
    let J := univ.filter fun t : R => x ∈ ports G U t.val
    have card := (sum_le_sum_of_subset (f := fun t : R => degIn G t.val x)
      (subset_univ J)).trans (contact_sum (L := L) (G := G) x |>.trans (three x a))
    have pos (d : R) (i : d ∈ J) : 1 ≤ degIn G d.val x :=
      (mem_filter.mp (mem_filter.mp i).2).2
    have m := (sum_le_sum pos).trans card
    simpa using m
  let tests : Tests G U R := {
    ports := fun t => offers G U t.val
    near := fun t => ports G U t.val
    sees := fun _ => filter_subset ..
    sub := fun _ => (filter_subset ..).trans (filter_subset ..)
    weight := fun t => w t.val
    supported := fun t => support _ t.property
    total := load
    priority := p
    adjacent := pair
    loss := fun t => loss t.val
    small := small
    six := fun t => (pieces _ t.property).2
    three := count
    live := fun t => Flat G U t.val
    flip := fun _ c d x diff same =>
      ⟨fun h => (changed c d x diff same).1 (mem_filter.mp h).2,
       (changed c d x diff same).2⟩
    done := fun t c => ¬Pattern G U t.val c
    closed := fun _ _ _ n _ p => n p.flat
    fix := fun _ _ p _ h => request fr p (mem_filter.mp h).2 }
  obtain ⟨c,proper,ok⟩ := simultaneous fr tests
  have col : ListCol G L (residual G S L (number ∘ c)) := by
    apply list_components
    intro D h
    by_contra n
    exact ok ⟨D,h⟩ (blocked ls h (pieces _ h).1 c n)
  obtain ⟨f,b,p⟩ := glue (fun x _ => mem_range.mpr (bound (c x)))
    (fun _ a _ k e t => proper _ a _ k e (inj t)) col
  exact ⟨f,fun x i => mem_range.mp (b x i),p⟩

theorem with_slack (ls : L ⊆ lo G S)
    (two : ∀ x ∈ S \ L, degIn G (S \ L) x ≤ 2)
    (join : ∀ x ∈ S \ L, ∀ y ∈ S \ L, ∀ z ∈ S \ L, x ≠ y → G.Adj x z → G.Adj y z → G.Adj x y)
    (three : ∀ x ∈ S \ L, degIn G L x ≤ 3)
    (w : Finset V → V → ℕ)
    (support : ∀ D, Component G L D → ∀ x, 0 < w D x → x ∈ offers G (S \ L) D)
    (le : ∀ D, Component G L D → ∀ x, w D x ≤ degIn G D x)
    (pair : ∀ x ∈ S \ L, ∀ y ∈ S \ L, G.Adj x y → ∀ D, Component G L D →
      ∀ E, Component G L E → w D x + w E y ≤ 3)
    (loss : Finset V → ℕ)
    (small : (∑ t : Row G L, loss t.val) ≤ 5)
    (pieces : ∀ D, Component G L D → TwoConnOn G D ∧ 6 ≤ (∑ x ∈ S \ L, w D x) + loss D) :
    ColOn G S 4 := by
  apply ordered ls two join three (fun D x => 2 * w D x) _ _ (fun _ => 0) _
    (fun D => 2 * loss D)
  · rw [← mul_sum]; omega
  · intro D h
    rw [← mul_sum]
    exact ⟨(pieces D h).1,by have := (pieces D h).2; omega⟩
  · exact fun D h x k => support D h x (by omega)
  · intro x a
    have k := (sum_le_sum (s := (univ : Finset (Row G L)))
      (fun d _ => le _ d.property x)).trans ((contact_sum x).trans (three x a))
    rw [← mul_sum]; omega
  · intro x a y b e t u _ _
    exact .inl (by have := pair x a y b e _ t.property _ u.property; omega)

theorem weighted (ls : L ⊆ lo G S)
    (two : ∀ x ∈ S \ L, degIn G (S \ L) x ≤ 2)
    (join : ∀ x ∈ S \ L, ∀ y ∈ S \ L, ∀ z ∈ S \ L, x ≠ y → G.Adj x z → G.Adj y z → G.Adj x y)
    (three : ∀ x ∈ S \ L, degIn G L x ≤ 3)
    (w : Finset V → V → ℕ)
    (support : ∀ D, Component G L D → ∀ x, 0 < w D x → x ∈ offers G (S \ L) D)
    (le : ∀ D, Component G L D → ∀ x, w D x ≤ degIn G D x)
    (pair : ∀ x ∈ S \ L, ∀ y ∈ S \ L, G.Adj x y → ∀ D, Component G L D →
      ∀ E, Component G L E → w D x + w E y ≤ 3)
    (pieces : ∀ D, Component G L D → TwoConnOn G D ∧ 6 ≤ ∑ x ∈ S \ L, w D x) :
    ColOn G S 4 := by
  exact with_slack ls two join three w support le pair (fun _ => 0)
    (by simp) (fun d h => by simpa using pieces d h)

theorem colour (ls : L ⊆ lo G S)
    (two : ∀ x ∈ S \ L, degIn G (S \ L) x ≤ 2)
    (join : ∀ x ∈ S \ L, ∀ y ∈ S \ L, ∀ z ∈ S \ L, x ≠ y → G.Adj x z → G.Adj y z → G.Adj x y)
    (three : ∀ x ∈ S \ L, degIn G L x ≤ 3)
    (pieces : ∀ D, Component G L D → TwoConnOn G D ∧ 6 ≤ (offers G (S \ L) D).card) :
    ColOn G S 4 := by
  classical
  let w := fun D x => if x ∈ offers G (S \ L) D then 1 else 0
  apply weighted ls two join three w
  · intro D _ x p
    by_contra missed
    simp [w,missed] at p
  · intro D _ x
    unfold w
    split
    next h => exact (mem_filter.mp (mem_filter.mp h).1).2
    exact Nat.zero_le _
  · intro x _ y _ _ D _ E _
    unfold w
    split_ifs <;> decide
  intro D h
  refine ⟨(pieces D h).1,?_⟩
  have sub : offers G (S \ L) D ⊆ S \ L := (filter_subset ..).trans (filter_subset ..)
  unfold w
  rw [← card_filter,filter_mem_eq_inter,inter_eq_right.mpr sub]
  exact (pieces D h).2

end ThreeEdges.Bits
