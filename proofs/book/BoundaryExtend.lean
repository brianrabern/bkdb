import BoundaryMinimal

/-! # Simultaneous extension from visible contacts -/
namespace ThreeEdges.Boundary
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest ThreeEdges.Fours ThreeEdges.Bits
open scoped Classical
variable {V T : Type} [Fintype V] [DecidableEq V] [Fintype T]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H S L : Finset V}
    {D : T → Finset V}


def Enough (G : SimpleGraph V) [DecidableRel G.Adj] (H U : Finset V) :=
  3 ≤ (signals G H U).card ∧ ((signals G H U).card = 3 →
    ∃ x ∈ signals G H U, ¬Once G H U x)

theorem simultaneous_signals (fr : Frame G H) (piece : ∀ t, Piece G H (D t))
    (one : ∀ x ∈ H, (visits G H D x).card + (waste G H D x).card ≤ 3)
    (cap : ∀ x ∈ H, (visits G H D x).card ≤ 3)
    (large : ∀ t, Enough G H (D t)) :
    ∃ c, Good G H c ∧ ∀ t, ListCol G (D t) (traceList G H c) := by
  classical
  obtain ⟨c,⟨proper,best⟩,separate⟩ := freeze fr piece one cap
  have lim := thin fr piece one proper best
  suffices ∃ f, ∀ t, Works G H (D t) c f by
    obtain ⟨f,h⟩ := this
    exact ⟨_,painted fr proper f,h⟩
  by_contra no
  obtain ⟨B,ess⟩ := minimal no
  let R (t : T) := Offer G H (D t) c
  let U := fun t => cells G H c (D t)
  let A := fun t => (U t).filter fun X => ∃ Y ∈ U t, Y ≠ X ∧ R t X Y
  let I := fun t => (signals G H (D t)).image (cell G H c)
  have many (t) (i : t ∈ B) : (signals G H (D t)).card = (I t).card :=
    (card_image_of_injOn (independent fr piece one ⟨proper,best⟩ ess t i)).symm
  have sub (t) (i : t ∈ B) : I t ⊆ A t := by
    intro X m
    obtain ⟨x,hx,rfl⟩ := mem_image.mp m
    obtain ⟨f,bad,_⟩ := ess.alone t i
    exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hx).1,
      compare_switch fr (piece t) proper (mem_filter.mp hx).2 f bad⟩
  have big (t) (i : t ∈ B) : 3 ≤ (A t).card :=
    (large t).1.trans ((many t i).le.trans (card_le_card (sub t i)))
  have offer (t) (_ : t ∈ B) (X) (m : X ∈ A t) : ∃ Y ∈ A t, Y ≠ X ∧ R t X Y := by
    obtain ⟨a,Y,b,n,h⟩ := mem_filter.mp m
    refine ⟨Y,mem_filter.mpr ⟨b,X,a,n.symm,?_⟩,n,h⟩
    obtain ⟨i,k⟩ := h
    exact ⟨i,fun f e => k f (by rw [Bool.xor_comm]; exact e)⟩
  have smaller (Q) : B.filter (fun t => Q ∈ A t) ⊆ loadAt G H D c Q := by
    intro t a
    obtain ⟨j,k⟩ := mem_filter.mp a
    exact mem_filter.mpr ⟨ess.sub j,(mem_filter.mp k).1⟩
  have size (Q) : (B.filter fun t => Q ∈ A t).card ≤ 3 := by
    refine (card_le_card (smaller Q)).trans ?_
    rcases lim Q with k|⟨x,i,_,sub⟩
    · exact k.trans (by decide)
    exact (card_le_card sub).trans (cap x i)
  have pair (Q R) (n : Q ≠ R) : (B.filter fun t => Q ∈ A t ∧ R ∈ A t).card ≤ 2 := by
    let U := B.filter fun t => Q ∈ A t ∧ R ∈ A t
    have l : U ⊆ loadAt G H D c Q := fun t i => by
      obtain ⟨a,b,_⟩ := mem_filter.mp i; exact mem_filter.mpr ⟨ess.sub a,(mem_filter.mp b).1⟩
    have r : U ⊆ loadAt G H D c R := fun t i => by
      obtain ⟨a,_,b⟩ := mem_filter.mp i; exact mem_filter.mpr ⟨ess.sub a,(mem_filter.mp b).1⟩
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
    exact (filter_subset ..).trans ess.sub
  have light (t) (i : t ∈ B) (e : (A t).card = 3) :
      ∃ Q ∈ A t, (B.filter fun r => Q ∈ A r).card ≤ 2 := by
    obtain ⟨x,m,n⟩ := (large t).2 (le_antisymm
      ((many t i).le.trans ((card_le_card (sub t i)).trans e.le)) (large t).1)
    refine ⟨cell G H c x,sub t i (mem_image_of_mem _ m),(card_le_card (smaller _)).trans ?_⟩
    rcases lim (cell G H c x) with a|⟨y,j,k,l⟩
    · exact a
    have u := (mem_filter.mp m).1
    have h := (mem_filter.mp u).1
    have same : x = y := mem_singleton.mp (by rw [← k]; exact self_cell h)
    subst y
    have r := one x h
    have w := card_pos.mpr (show (waste G H D x).Nonempty from
      ⟨t,mem_filter.mpr ⟨visits_iff.mpr u,n⟩⟩)
    exact (card_le_card l).trans (by omega)
  let b (t : T) (X Y : Finset V) := if h : R t X Y then h.choose else false
  obtain ⟨f,ok⟩ := Forest.solve (fits_three big size pair light offer) b
  apply ess.lose f
  intro t i
  obtain ⟨X,Y,rel,eq⟩ := ok t i
  rw [show b t X Y = rel.choose from dite_eq_left rel] at eq
  exact rel.choose_spec f eq

theorem signal_colour (ls : L ⊆ lo G S)
    (two : ∀ x ∈ S \ L, degIn G (S \ L) x ≤ 2)
    (join : ∀ x ∈ S \ L, ∀ y ∈ S \ L, ∀ z ∈ S \ L, x ≠ y → G.Adj x z → G.Adj y z → G.Adj x y)
    (one : ∀ x ∈ S \ L, (visits G (S \ L) (fun d : Row G L => d.val) x).card +
      (waste G (S \ L) (fun d : Row G L => d.val) x).card ≤ 3)
    (large : ∀ d : Row G L, Enough G (S \ L) d.val) : ColOn G S 4 := by
  have fr : Frame G (S \ L) := ⟨Bits.initial two,two,join⟩
  obtain ⟨c,proper,ok⟩ := simultaneous_signals fr (fun d : Row G L => lowPiece ls d.property) one
    (fun x h => (Nat.le_add_right ..).trans (one x h)) large
  have col : ListCol G L (residual G S L (Bits.number ∘ c)) := by
    apply list_components
    intro D h
    exact ok ⟨D,h⟩
  obtain ⟨f,b,p⟩ := glue (fun x _ => mem_range.mpr (Bits.bound (c x)))
    (fun _ a _ k e t => proper _ a _ k e (Bits.inj t)) col
  exact ⟨f,fun x i => mem_range.mp (b x i),p⟩

end ThreeEdges.Boundary
