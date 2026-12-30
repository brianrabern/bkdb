import BoundaryBinary
import BitColour

/-! # A single contact controls a binary comparison through any number of cuts -/
namespace ThreeEdges.Boundary
open SimpleGraph Finset Function BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest ThreeEdges.Bits
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D H : Finset V} {c d : V → Colour} {x : V}

abbrev traceList (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) (c : V → Colour) :=
  leftOver (range 4) (anchors G H) (Bits.number ∘ c)

structure Piece (G : SimpleGraph V) [DecidableRel G.Adj] (H D : Finset V) : Prop where
  ne : D.Nonempty
  conn : ConnOn G D
  cap : ∀ i ∈ D, degIn G D i + (anchors G H i).card ≤ (range 4).card

def Once (G : SimpleGraph V) [DecidableRel G.Adj] (H D : Finset V) (x : V) :=
  ∃ i ∈ D, x ∈ anchors G H i ∧ ∀ j ∈ D, j ≠ i → x ∉ anchors G H j

def Live (G : SimpleGraph V) [DecidableRel G.Adj] (H D : Finset V) (c : V → Colour) :=
  ∃ a : V → Colour, (∀ z, (a z).1 = (c z).1) ∧ ¬ListCol G D (traceList G H a)

variable (t : Piece G H D)
include t
omit [DecidableEq V] in
theorem stuck (n : ¬ListCol G D (traceList G H c)) : Bad G D (traceList G H c) := by
  refine ⟨fun i h => ?_,n⟩
  have a := le_card_sdiff ((anchors G H i).image (Bits.number ∘ c)) (range 4)
  have b := card_image_le (s := anchors G H i) (f := Bits.number ∘ c)
  have l := t.cap i h
  unfold traceList leftOver
  omega

/-- Count the colours of the first pair left at a vertex. Taking twice
the same colour also recovers ordinary colour membership. -/
theorem count (n : ¬ListCol G D (traceList G H c))
    (i) (m : i ∈ D) (a b : ℕ) :
    pop (traceList G H c i) a b +
      (∑ y ∈ anchors G H i, pop {Bits.number (c y)} a b) = pop (range 4) a b := by
  have k : (traceList G H c i).card ≤ degIn G D i :=
    le_of_not_gt fun r => n (listCol_of_surplus t.conn (stuck t n).1 m r)
  let f := Bits.number ∘ c
  let J := anchors G H i
  have inj : Set.InjOn f ↑J := by
    have e := le_card_sdiff (J.image f) (range 4)
    have l : degIn G D i + J.card ≤ (range 4).card := t.cap _ m
    change ((range 4) \ J.image f).card ≤ _ at k
    exact card_image_iff.mp (le_antisymm card_image_le (by omega))
  have eq : (∑ y ∈ J, pop {f y} a b) = pop (J.image f) a b := by
    rw [← sum_image inj (f := fun y => pop {y} a b)]
    simp [pop,sum_add_distrib,eq_comm]
  change pop (range 4 \ J.image f) a b + (∑ y ∈ J, pop {f y} a b) = _
  rw [eq]
  have sub : J.image f ⊆ range 4 := image_subset_iff.mpr (fun y _ => mem_range.mpr (Bits.bound _))
  simp only [pop,mem_sdiff]
  split_ifs <;> grind

/-- Two blocked lists cannot differ in just one contact's contribution
to a pair of colours. No restriction on the blocks of the piece. -/
theorem locked (o : Once G H D x) (n : ¬ListCol G D (traceList G H c))
    (p : ¬ListCol G D (traceList G H d)) (a b : ℕ)
    (e : ∀ y, y ≠ x → pop {Bits.number (c y)} a b = pop {Bits.number (d y)} a b) :
    pop {Bits.number (c x)} a b = pop {Bits.number (d x)} a b := by
  obtain ⟨i,m,r,k⟩ := o
  have u := pin (decompose t.conn t.ne) a b (stuck t n) (stuck t p) i m (by
    intro j l h
    have eq := count t n j l a b
    rw [sum_congr rfl (show ∀ y ∈ anchors G H j,
        pop {Bits.number (c y)} a b = pop {Bits.number (d y)} a b from
        fun y g => e y (by rintro rfl; exact k _ l h g))] at eq
    exact Nat.add_right_cancel (eq.trans (count t p _ l a b).symm))
  have eq := (count t n _ m a b).trans (count t p _ m a b).symm
  rw [u,← add_sum_erase _ _ r,← add_sum_erase (anchors G H i)
    (fun y => pop {Bits.number (d y)} a b) r] at eq
  have same := sum_congr (s₁ := (anchors G H i).erase x) rfl
    (show ∀ y ∈ (anchors G H i).erase x, pop {Bits.number (c y)} a b =
      pop {Bits.number (d y)} a b from fun y h => e y (mem_erase.mp h).1)
  rw [same] at eq
  omega

omit t in
private theorem first (a b : Colour) :
    pop {Bits.number a} 0 1 = pop {Bits.number b} 0 1 ↔ a.1 = b.1 := by
  revert a b
  decide

theorem change (o : Once G H D x) (diff : (d x).1 ≠ (c x).1)
    (same : ∀ y, y ≠ x → d y = c y) (l : Live G H D c) : ¬Live G H D d := by
  obtain ⟨f,h,n⟩ := l
  rintro ⟨g,k,p⟩
  have a := (first _ _).mp (locked t o n p 0 1 (fun y e =>
    (first _ _).mpr (by rw [h,k,same y e])))
  rw [h,k] at a
  exact diff a.symm

end ThreeEdges.Boundary
