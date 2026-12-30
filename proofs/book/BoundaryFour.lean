import BoundaryFreeze

/-! # Four contacts suffice at every order -/
namespace ThreeEdges.Boundary
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest ThreeEdges.Fours ThreeEdges.Bits
open scoped Classical
variable {V T : Type} [Fintype V] [DecidableEq V] [Fintype T]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H S L : Finset V}
    {D : T → Finset V}

omit [Fintype V] in
theorem separate_ports {x y : V} {U : Finset V} (c : V → Colour)
    (hx : x ∈ single G H U) (hy : y ∈ ports G H U) (e : y ≠ x) :
    cell G H c y ≠ cell G H c x := by
  intro eq
  have v := self_cell (G := G) (c := c) (mem_filter.mp hy).1
  rw [eq] at v
  exact (mem_filter.mp hx).2.2 y hy (((mem_filter.mp v).2.1.resolve_left e).symm)

theorem assign (fr : Frame G H) (piece : ∀ t, Piece G H (D t))
    (one : ∀ x ∈ H, (visits G H D x).card + (waste G H D x).card ≤ 3)
    (cap : ∀ x ∈ H, (visits G H D x).card ≤ 3)
    (large : ∀ t, 4 ≤ (single G H (D t)).card) :
    ∃ c, Good G H c ∧ ∀ t, ListCol G (D t) (traceList G H c) := by
  classical
  obtain ⟨c,⟨proper,best⟩,separate⟩ := freeze fr piece one cap
  have lim := thin fr piece one proper best
  let B := active G H D c
  let wins (t : T) (f : Finset V → Bool) := ListCol G (D t) (traceList G H (paint G H c f))
  let R (t : T) (X Y : Finset V) :=
    ∃ a : Bool, ∀ f : Finset V → Bool, (f X ^^ f Y) = a → wins t f
  let U := fun t => cells G H c (D t)
  let A := fun t => (U t).filter fun X => ∃ Y ∈ U t, Y ≠ X ∧ R t X Y
  have big (t) (_ : t ∈ B) : 4 ≤ (A t).card := by
    let I := (single G H (D t)).image (cell G H c)
    have many : 4 ≤ I.card := by
      unfold I
      rw [card_image_of_injOn (distinct c)]
      exact large t
    have sub : I ⊆ U t := image_mono _ single_sub
    refine many.trans (card_le_card (show I ⊆ A t from ?_))
    intro X m
    refine mem_filter.mpr ⟨sub m,?_⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp m
    rcases partner (piece t) (once_of_single hx) c with all|⟨y,hy,e,b,k⟩
    · obtain ⟨Y,m,n⟩ := exists_mem_ne (show 1 < I.card by omega) (cell G H c x)
      exact ⟨Y,sub m,n,false,fun f _ => all (fun v => f (cell G H c v))⟩
    have ne := separate_ports c hx hy e
    exact ⟨_,mem_image_of_mem (cell G H c) hy,ne,b,fun f => k (fun v => f (cell G H c v))⟩
  have offer (t) (_ : t ∈ B) (X) (m : X ∈ A t) : ∃ Y ∈ A t, Y ≠ X ∧ R t X Y := by
    obtain ⟨a,Y,b,n,h⟩ := mem_filter.mp m
    refine ⟨Y,mem_filter.mpr ⟨b,X,a,n.symm,?_⟩,n,h⟩
    obtain ⟨i,k⟩ := h
    exact ⟨i,fun f e => k f (by rw [Bool.xor_comm]; exact e)⟩
  have smaller (Q) : B.filter (fun t => Q ∈ A t) ⊆ loadAt G H D c Q := by
    intro t a
    obtain ⟨j,k⟩ := mem_filter.mp a
    exact mem_filter.mpr ⟨j,(mem_filter.mp k).1⟩
  have size (Q) : (B.filter fun t => Q ∈ A t).card ≤ 3 := by
    refine (card_le_card (smaller Q)).trans ?_
    rcases lim Q with k|⟨x,i,_,sub⟩
    · exact k.trans (by decide)
    exact (card_le_card sub).trans (cap x i)
  have pair (Q R) (n : Q ≠ R) : (B.filter fun t => Q ∈ A t ∧ R ∈ A t).card ≤ 2 := by
    let U := B.filter fun t => Q ∈ A t ∧ R ∈ A t
    have l : U ⊆ loadAt G H D c Q := fun t i => by
      obtain ⟨a,b,_⟩ := mem_filter.mp i; exact mem_filter.mpr ⟨a,(mem_filter.mp b).1⟩
    have r : U ⊆ loadAt G H D c R := fun t i => by
      obtain ⟨a,_,b⟩ := mem_filter.mp i; exact mem_filter.mpr ⟨a,(mem_filter.mp b).1⟩
    rcases lim Q with k|⟨x,i,e,u⟩
    · exact (card_le_card l).trans k
    rcases lim R with k|⟨y,j,d,v⟩
    · exact (card_le_card r).trans k
    by_contra! largeU
    have high : 3 ≤ U.card := largeU
    have a := eq_of_subset_of_card_le (l.trans u) ((cap x i).trans high)
    have b := eq_of_subset_of_card_le (r.trans v) ((cap y j).trans high)
    apply separate x i y j (by rintro rfl; exact n (e.trans d.symm)) (a.symm.trans b)
    refine ⟨le_antisymm (cap x i) (high.trans (card_le_card (l.trans u))),?_⟩
    rw [← a]
    exact filter_subset ..
  let b (t : T) (X Y : Finset V) := if h : R t X Y then h.choose else false
  obtain ⟨f,ok⟩ := Forest.solve (fits big size pair offer) b
  refine ⟨_,painted fr proper f,fun t => ?_⟩
  by_cases i : t ∈ B
  · obtain ⟨X,Y,rel,eq⟩ := ok t i
    rw [show b t X Y = rel.choose from dite_eq_left rel] at eq
    exact rel.choose_spec f eq
  by_contra bad
  exact i (mem_filter.mpr ⟨mem_univ _,paint G H c f,fun _ => rfl,bad⟩)

theorem four (ls : L ⊆ lo G S)
    (two : ∀ x ∈ S \ L, degIn G (S \ L) x ≤ 2)
    (join : ∀ x ∈ S \ L, ∀ y ∈ S \ L, ∀ z ∈ S \ L, x ≠ y → G.Adj x z → G.Adj y z → G.Adj x y)
    (one : ∀ x ∈ S \ L, (visits G (S \ L) (fun d : Row G L => d.val) x).card +
      (waste G (S \ L) (fun d : Row G L => d.val) x).card ≤ 3)
    (large : ∀ d : Row G L, 4 ≤ (single G (S \ L) d.val).card) : ColOn G S 4 := by
  have fr : Frame G (S \ L) := ⟨Bits.initial two,two,join⟩
  obtain ⟨c,proper,ok⟩ := assign fr (fun d : Row G L => lowPiece ls d.property) one
    (fun x h => (Nat.le_add_right ..).trans (one x h)) large
  have col : ListCol G L (residual G S L (Bits.number ∘ c)) := by
    apply list_components
    intro D h
    exact ok ⟨D,h⟩
  obtain ⟨f,b,p⟩ := glue (fun x _ => mem_range.mpr (Bits.bound (c x)))
    (fun _ a _ k e t => proper _ a _ k e (Bits.inj t)) col
  exact ⟨f,fun x i => mem_range.mp (b x i),p⟩

end ThreeEdges.Boundary
