import BoundaryWeight

/-! A contact may use many edges. A switch can lose its effect only
when its two vertices have identical weights on every balanced test. -/
namespace ThreeEdges.Boundary
open Function Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest ThreeEdges.Fours ThreeEdges.Bits
open scoped Classical
variable {V T : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D H S L : Finset V} {x y : V} {w : V → ℤ} {a : ℕ} {c : V → Colour}

def Seen (G : SimpleGraph V) [DecidableRel G.Adj] (H D : Finset V) (x : V) :=
  (∃ w, Balanced G w D ∧ weight G D w x ≠ 0) ∧
  ∀ y, G.Adj x y → (∃ i ∈ D, G.Adj i y) → y ∈ H →
    ∃ w, Balanced G w D ∧ weight G D w x ≠ weight G D w y

variable (fr : Frame G H) (p : Piece G H D) (proper : Good G H c)
include fr proper p in
theorem release (i : x ∈ H) (seen : Seen G H D x) (f g : Finset V → Bool)
    (diff : g (cell G H c x) ≠ f (cell G H c x))
    (same : ∀ Q, Q ≠ cell G H c x → g Q = f Q)
    (bad : ¬ListCol G D (traceList G H (paint G H c f))) :
    ListCol G D (traceList G H (paint G H c g)) := by
  by_contra no
  let X := cell G H c x
  let d := paint G H c f
  let e := paint G H c g
  let u := d x
  have ne : e x ≠ u := by
    intro h
    have k := congrArg Prod.snd h
    simp only [e,u,d,paint,Bool.xor_right_inj] at k
    exact diff k
  have sub : X ⊆ H := filter_subset ..
  have adj (a) (ha : a ∈ X) (b) (hb : b ∈ X) (n : a ≠ b) : G.Adj a b := by
    rcases (mem_filter.mp ha).2.1 with rfl|r
    · exact ((mem_filter.mp hb).2.1.resolve_left n.symm).symm
    rcases (mem_filter.mp hb).2.1 with rfl|s
    · exact r
    exact fr.join _ (sub ha) _ (sub hb) _ i n r s
  have me : x ∈ X := self_cell i
  have eq (w) (b : Balanced G w D) :
      weight G D w x = ∑ y ∈ X, if number (e y) = number u then weight G D w y else 0 := by
    have h := (equation p b bad _ (Bits.bound u)).trans (equation p b no _ (Bits.bound u)).symm
    rw [← sum_sdiff sub,← sum_sdiff sub] at h
    have r : ∀ y ∈ H \ X, paint G H c f y = paint G H c g y := by
      intro y m
      have j := mem_sdiff.mp m
      have v : cell G H c y ≠ cell G H c x := fun a =>
        j.2 (by unfold X; rw [← a]; exact self_cell j.1)
      simp [paint,same _ v]
    have t := sum_congr (s₁ := H \ X) rfl (fun y m =>
      show (if number (paint G H c f y) = number u then weight G D w y else 0) =
           (if number (paint G H c g y) = number u then weight G D w y else 0) by rw [r _ m])
    rw [t] at h
    refine Eq.trans ?_ (add_left_cancel h)
    rw [sum_eq_single_of_mem x me (fun y j n => ite_eq_right (fun z =>
      painted fr proper f _ (sub j) _ i (adj _ j _ me n) (Bits.inj z)))]
    exact (ite_eq_left (show number (paint G H c f x) = number u from rfl)).symm
  obtain ⟨w,b,h⟩ := seen.1
  have ex : ∃ y ∈ X, e y = u ∧ ∃ k ∈ D, G.Adj k y := by
    by_contra! none
    apply h
    rw [eq w b]
    apply sum_eq_zero
    intro y j
    split
    next same => exact sum_eq_zero fun k l => ite_eq_right (none y j (Bits.inj same) k l)
    rfl
  obtain ⟨y,j,r,v⟩ := ex
  obtain ⟨w,b,n⟩ := seen.2 y (adj x me y j (by rintro rfl; contradiction)) v (sub j)
  apply n
  rw [eq w b,sum_eq_single_of_mem y j]
  · simp [r]
  intro z k l
  exact ite_eq_right (fun a => painted fr proper g _ (sub k) _ (sub j) (adj z k y j l)
    ((Bits.inj a).trans r.symm))

end ThreeEdges.Boundary
