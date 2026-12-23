import Separation

/-!
# A shortage points to a spare seat

Draw an arrow for each mobile vertex shared by two labels. It points
from the label it occupies to its other label. Only the initial full
state is used for counting. At a label with a private exit, outgoing
arrows cover the nonprivate occupants, apart from fixed exceptions
paired with distinct fixed exceptions outside.
-/

namespace ThreeEdges.Support

open Finset
variable {V I L : Type} [DecidableEq V] [DecidableEq I] [DecidableEq L]

/-- The side is the side on which the vertex can be released.
The carrier normally has four occupants on the opposite side. -/
structure Rows (V I L : Type) where
  index : V → I
  side : L → Bool
  codes : L → Finset I
  carrier : L → Finset V
  separate : ∀ {i j c}, c ∈ codes i → c ∈ codes j → i = j

namespace Rows
variable (A : Rows V I L) (s : Sides V)

def pool (i : L) (X : Finset V) := X.filter fun v => A.index v ∈ A.codes i

def outside (i : L) := A.pool i (s (A.side i))
def inside (i : L) := A.pool i (s (!A.side i))

variable [Fintype V]

/-- A deficit of one is tolerated among the nonprivate vertices.
We track only private vertices on their release side. -/
def debt (i : L) :=
  2 * (A.outside s i).card + 7 - ((A.carrier i).card + (A.pool i univ).card)

def score [Fintype L] := ∑ i, A.debt s i

omit [DecidableEq L] in
theorem total (i : L) (full : ∀ b, Disjoint (s b) (s (!b)) ∧
    ∀ v, v ∈ s b ∨ v ∈ s (!b)) :
    (A.pool i univ).card = (A.outside s i).card + (A.inside s i).card := by
  obtain ⟨dis,fill⟩ := full (A.side i)
  have eq : A.pool i univ = A.outside s i ∪ A.inside s i := by
    ext v
    simp only [pool,outside,inside,mem_filter,mem_univ,true_and,mem_union]
    exact ⟨fun m => (fill v).imp (fun h => ⟨h,m⟩) (fun h => ⟨h,m⟩),fun h => h.elim And.right And.right⟩
  rw [eq]
  apply card_union_of_disjoint
  exact dis.mono (filter_subset ..) (filter_subset ..)

/-- Only the two ends of an arrow matter. Parallel arrows are allowed. -/
structure Arrows (V L : Type) where
  shared : Finset V
  tail : V → L
  head : V → L

namespace Arrows
variable (E : Arrows V L)

def leave (i : L) := E.shared.filter fun v => E.tail v = i
def enter (i : L) := E.shared.filter fun v => E.head v = i

omit [DecidableEq V] [Fintype V] in
theorem sink [Fintype L] {i : L} (more : (E.enter i).card < (E.leave i).card) :
    ∃ j, (E.leave j).card < (E.enter j).card := by
  have count (f : V → L) :
      ∑ j, (E.shared.filter fun v => f v = j).card = E.shared.card := by
    simp only [card_filter]
    rw [sum_comm]
    simp
  by_contra! no
  have lt := sum_lt_sum (s := univ) (fun j _ => no j) ⟨i,mem_univ _,more⟩
  unfold enter leave at lt
  rw [count,count] at lt
  exact (lt_irrefl _ lt)

end Arrows

/-- At an open label the occupants are private, shared, or fixed.
Every fixed exception on the support costs a distinct place outside,
as for an anchor paired with a missing tip. -/
structure OpenRow (E : Arrows V L) (i : L) : Prop where
  seats : ((A.carrier i) ∩ s (!A.side i)).card = 4
  privateOut : A.outside s i ⊆ A.carrier i
  incoming : E.enter i ⊆ (A.carrier i ∩ s (A.side i)) \ A.outside s i
  fixed : (((A.carrier i ∩ s (!A.side i)) \ A.inside s i) \ E.leave i).card ≤
    (((A.carrier i ∩ s (A.side i)) \ A.outside s i) \ E.enter i).card

omit [Fintype V] in
theorem OpenRow.bound {A : Rows V I L} {s : Sides V} {E : Arrows V L} {i : L}
    (h : A.OpenRow s E i) (dis : Disjoint (s (A.side i)) (s (!A.side i))) :
    (A.outside s i).card + 8 + (E.enter i).card ≤
      (A.carrier i).card + (A.inside s i).card + (E.leave i).card := by
  have left := card_sdiff_add_card_eq_card h.incoming
  have ext := card_sdiff_add_card_eq_card (show A.outside s i ⊆ A.carrier i ∩ s (A.side i)
    from subset_inter h.privateOut (filter_subset ..))
  have both := card_le_card (show (A.carrier i ∩ s (A.side i)) ∪
      (A.carrier i ∩ s (!A.side i)) ⊆ A.carrier i from union_subset inter_subset_left inter_subset_left)
  rw [card_union_of_disjoint (dis.mono inter_subset_right inter_subset_right)] at both
  have cut (X Y : Finset V) : X.card ≤ (X \ Y).card + Y.card := by
    have le := card_le_card (show X ⊆ X \ Y ∪ Y by intro v hv; simp [hv])
    exact le.trans (card_union_le ..)
  have a := cut (A.carrier i ∩ s (!A.side i)) (A.inside s i)
  have b := cut ((A.carrier i ∩ s (!A.side i)) \ A.inside s i) (E.leave i)
  have := h.fixed
  have := h.seats
  omega

end Rows
end ThreeEdges.Support
