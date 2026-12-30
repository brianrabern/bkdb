import BoundarySwitch

/-! # Simultaneous extension across arbitrary connected low components

A high whose clique sends exactly one edge into a piece can break that
piece by a single binary comparison. No linear independence is assumed.
-/
namespace ThreeEdges.Boundary
open Function Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest ThreeEdges.Fours ThreeEdges.Bits
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S L H D : Finset V}

theorem lowPiece (ls : L ⊆ lo G S) (d : Component G L D) :
    Piece G (S \ L) D := by
  refine ⟨d.nonempty,d.conn,fun i h => ?_⟩
  change degIn G D i + degIn G (S \ L) i ≤ _
  rw [d.degree h,← degIn_union disjoint_sdiff,union_sdiff_of_subset
    (ls.trans (filter_subset ..)),(mem_filter.mp (ls (d.sub h))).2,card_range]

theorem missed {x : V} {c d : V → Colour} (same : ∀ y, y ≠ x → d y = c y)
    (out : x ∉ ports G H D) (h : Live G H D d) : Live G H D c := by
  obtain ⟨a,f,n⟩ := h
  let b := update a x (c x)
  refine ⟨b,fun y => ?_,?_⟩
  · by_cases e : y = x
    · simp [b,e]
    rw [show b y = a y from update_of_ne e _ _,f,same y e]
  rintro ⟨g,l,p⟩
  apply n
  refine ⟨g,fun i m => ?_,p⟩
  have eq : (anchors G H i).image (Bits.number ∘ b) = (anchors G H i).image (Bits.number ∘ a) := by
    apply image_congr
    intro z k
    have ne : z ≠ x := by
      rintro rfl
      exact out (mem_filter.mpr ⟨(mem_anchors.mp k).1,
        degIn_pos_iff.mpr ⟨i,m,(mem_anchors.mp k).2.symm⟩⟩)
    simp only [b,comp_apply,update_of_ne ne]
  simpa only [traceList,leftOver,eq] using l i m

omit [DecidableEq V] in
theorem single_sub : single G H D ⊆ ports G H D := filter_subset ..

omit [DecidableEq V] in
theorem once_of_single {x : V} (h : x ∈ single G H D) : Once G H D x :=
  (mem_filter.mp h).2.1

variable [Fintype V]

/-- The weight can be chosen separately for each incidence. A component
needs twelve units; a high supplies six, at most three at a time.
The entire family may fall short by eleven. -/
theorem pack (ls : L ⊆ lo G S)
    (two : ∀ x ∈ S \ L, degIn G (S \ L) x ≤ 2)
    (join : ∀ x ∈ S \ L, ∀ y ∈ S \ L, ∀ z ∈ S \ L, x ≠ y → G.Adj x z → G.Adj y z → G.Adj x y)
    (w : Row G L → V → ℕ)
    (sub : ∀ d x, 0 < w d x → x ∈ single G (S \ L) d.val)
    (small : ∀ d x, w d x ≤ 3)
    (total : ∀ x ∈ S \ L, ∑ d, w d x ≤ 6)
    (near : ∀ x ∈ S \ L, (univ.filter fun d : Row G L => x ∈ ports G (S \ L) d.val).card ≤ 3)
    (budget : ∑ d, (12 - ∑ x ∈ S \ L, w d x) ≤ 11) :
    ColOn G S 4 := by
  classical
  have fr : Frame G (S \ L) := ⟨Bits.initial two,two,join⟩
  let tests : Tests G (S \ L) (Row G L) := {
    ports := fun d => single G (S \ L) d.val
    near := fun d => ports G (S \ L) d.val
    sees := fun d => single_sub
    sub := fun d => single_sub.trans (filter_subset ..)
    weight := w
    supported := sub
    loss := fun d => 12 - ∑ x ∈ S \ L, w d x
    small := budget
    six := fun d => by omega
    total := total
    priority := fun _ => 0
    adjacent := fun x _ y _ _ d e _ _ => .inl (by have := small d x; have := small e y; omega)
    three := near
    live := fun d => Live G (S \ L) d.val
    flip := fun d _ _ _ diff same =>
      ⟨fun h => change (lowPiece ls d.property) (once_of_single h) diff same,missed same⟩
    done := fun d c => ListCol G d.val (traceList G (S \ L) c)
    closed := fun _ c _ n f => by exact of_not_not fun h => n ⟨paint G _ c f,fun _ => rfl,h⟩
    fix := fun d c _ _ h => control (lowPiece ls d.property) h c }
  obtain ⟨c,proper,ok⟩ := simultaneous fr tests
  have col : ListCol G L (residual G S L (Bits.number ∘ c)) := by
    apply list_components
    intro D h
    exact ok ⟨D,h⟩
  obtain ⟨f,b,p⟩ := glue (fun x _ => mem_range.mpr (Bits.bound (c x)))
    (fun _ a _ k e t => proper _ a _ k e (Bits.inj t)) col
  exact ⟨f,fun x i => mem_range.mp (b x i),p⟩

/-- In particular it suffices to have six single contacts per piece,
allowing a total shortage of five over the entire graph. -/
theorem six (ls : L ⊆ lo G S)
    (two : ∀ x ∈ S \ L, degIn G (S \ L) x ≤ 2)
    (join : ∀ x ∈ S \ L, ∀ y ∈ S \ L, ∀ z ∈ S \ L, x ≠ y → G.Adj x z → G.Adj y z → G.Adj x y)
    (three : ∀ x ∈ S \ L, degIn G L x ≤ 3)
    (enough : ∑ d : Row G L, (6 - (single G (S \ L) d.val).card) ≤ 5) :
    ColOn G S 4 := by
  classical
  let w := fun d : Row G L => fun x => if x ∈ single G (S \ L) d.val then 2 else 0
  refine pack ls two join w ?_ ?_ ?_ ?_ ?_
  · intro d x; unfold w; split <;> simp_all only [Nat.lt_irrefl, implies_true]
  · intro d x; unfold w; split <;> decide
  · intro x h
    have le (d : Row G L) (_ : d ∈ univ) : w d x ≤ 2 * degIn G d.val x := by
      unfold w
      split
      next a => have := (mem_filter.mp (single_sub a)).2; omega
      exact Nat.zero_le _
    have b := sum_le_sum le
    rw [← mul_sum] at b
    have := (contact_sum (G := G) (L := L) x).trans (three x h)
    omega
  · intro x h
    let J := univ.filter fun d : Row G L => x ∈ ports G (S \ L) d.val
    have lim := (sum_le_sum_of_subset (f := fun d : Row G L => degIn G d.val x)
      (subset_univ J)).trans ((contact_sum x).trans (three x h))
    have pos (d : Row G L) (i : d ∈ J) : 1 ≤ degIn G d.val x :=
      (mem_filter.mp (mem_filter.mp i).2).2
    simpa [J] using (sum_le_sum pos).trans lim
  have eq (d : Row G L) (_ : d ∈ univ) :
      12 - ∑ x ∈ S \ L, w d x = 2*(6 - (single G (S \ L) d.val).card) := by
    have sub : single G (S \ L) d.val ⊆ S \ L := single_sub.trans (filter_subset ..)
    unfold w
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub,sum_const,smul_eq_mul]
    omega
  rw [sum_congr rfl eq,← mul_sum]
  omega

end ThreeEdges.Boundary
