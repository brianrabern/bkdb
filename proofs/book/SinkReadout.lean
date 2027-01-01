import SinkRoot

/-! # One set of coefficients reads the contact at every position -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.V3.Partition Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D Q C Y U H : Finset V} {v w x y z : V} {c d : V → ℕ}
namespace RowFrame
open ThreeEdges.Boundary
variable (p : RowFrame G D Q Y) (g : Component G D C) (zc : z ∈ C)
    (xq : x ∈ Q) (j : z ∈ anchors G D x)
local notation "E" => ((Y \ Q) \ attached G D Q)
include p g zc xq j

theorem certificate (col : FourOn G (Y \ Q) c) :
    ∃ d, FourOn G (insert x E) d ∧ d x = c z ∧ (∀ v ∈ E, d v = c v) ∧
      ¬ ListCol G C (palette G (insert x E) d) := by
  let d := fun v => if v = x then c z else c v
  have same (v) (k : v ∈ Y \ Q) : d v = c v :=
    ite_eq_right fun (e : v = x) => (mem_sdiff.mp k).2 (e.symm ▸ xq)
  have t : FourOn G (Y \ Q) d := by
    constructor
    · intro v k
      rw [same v k]; exact col.bound _ k
    intro v k u l
    rw [same v k,same u l]; exact col.valid _ k _ l
  have h := p.sub (g.sub zc)
  have dx : d x = c z := by simp [d]
  exact ⟨d,p.outside xq t (dx.symm ▸ col.bound _ h),dx,
    fun _ k => same _ (mem_sdiff.mp k).1,p.fails g zc xq j t (dx.trans (same _ h).symm)⟩

theorem full_piece (col : FourOn G (Y \ Q) c) (i : v ∈ C) : degIn G Y v = 4 := by
  obtain ⟨d,_,_,_,bad⟩ := p.certificate g zc xq j col
  obtain ⟨dis,sub,h⟩ := p.small g zc xq j
  have e := (tight_lists h bad i).1
  have a := le_card_sdiff ((anchors G (insert x E) v).image d) (range 4)
  have b := card_image_le (f := d) (s := anchors G (insert x E) v)
  have l := degIn_mono (G := G) sub v
  rw [degIn_union dis] at l
  change _ ≤ degIn G (insert x E) v at b
  rw [card_range] at a
  unfold palette at e
  have := p.low _ (g.sub i)
  omega

/-- Only the sum over the exterior depends on the position.
The weights, the root and the right hand side can all be fixed in advance. -/
theorem equation {w : V → ℤ} (balance : Balanced G w C)
    (col : FourOn G (Y \ Q) c) (a : ℕ) (ha : a < 4) :
    (if c z = a then w z else 0) +
      (∑ v ∈ E, if c v = a then weight G C w v else 0) = ∑ u ∈ C, w u := by
  obtain ⟨d,paint,dx,keep,bad⟩ := p.certificate g zc xq j col
  obtain ⟨dis,_,h⟩ := p.small g zc xq j
  have eq : (insert x E ∪ C) \ C = insert x E :=
    by
      ext v
      simp only [mem_sdiff,mem_union]
      exact ⟨fun k => k.1.resolve_right k.2,fun l => ⟨.inl l,disjoint_left.mp dis l⟩⟩
  have no : ¬ListCol G C (residual G (insert x E ∪ C) C d) := by
    unfold BK9.V3.residual GallaiForest.left
    rw [eq]; exact bad
  have r := failed_sum h balance paint no dis ha
  have out : x ∉ E := fun l => (mem_sdiff.mp (mem_sdiff.mp l).1).2 xq
  rw [sum_insert out,dx,one_weight (p.single g zc xq j)] at r
  refine Eq.trans ?_ r
  exact congrArg (_ + ·) (sum_congr rfl fun v i => by rw [keep v i])

omit g zc xq j in
theorem full (col : FourOn G (Y \ Q) c) (i : v ∈ attached G D Q) : degIn G Y v = 4 := by
  obtain ⟨k,z,h,walk⟩ := mem_filter.mp i
  obtain ⟨C,b,vc⟩ := component_exists G k
  obtain ⟨x,l,u⟩ := mem_biUnion.mp h
  have zc := b.contains vc (Reach.symm walk (mem_anchors.mp u).1)
  exact p.full_piece b zc l u col vc

end RowFrame

/-- The same integer function works across all positions and all
colourings. Even the choice of an extension is immaterial. -/
theorem contact_formula (k : z ∈ Q.biUnion (anchors G D)) :
    ∃ (w : V → ℤ) (m : ℤ), ∀ Y, RowFrame G D Q Y → ∀ c, FourOn G (Y \ Q) c →
      ∀ a : ℕ, a < 4 →
      (if c z = a then (1 : ℤ) else 0) +
        (∑ v ∈ (Y \ Q) \ attached G D Q, if c v = a then w v else 0) = m := by
  obtain ⟨x,l,u⟩ := mem_biUnion.mp k
  obtain ⟨C,g,i⟩ := component_exists G (mem_anchors.mp u).1
  obtain ⟨w,b,r,_⟩ := ThreeEdges.Boundary.rooted g.conn g.nonempty z i
  exact ⟨ThreeEdges.Boundary.weight G C w,∑ v ∈ C, w v,
    fun _ p _ col a ha => by simpa only [r] using p.equation g i l u b col a ha⟩

#print axioms contact_formula
end ThreeEdges.Support.Policy
