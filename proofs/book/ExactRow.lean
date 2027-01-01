import SpareCycle

/-! # An offered core remembers the entire row -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.V3.Partition Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t : Sides V} {b : Bool} {K : Holds V}
    {C D A B Q R W T : Finset V} {v w x y z i : V}
    {J : SimpleGraph V} [DecidableRel J.Adj]

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) s) (o : P.Offer G r K s b i W)
include m sel sink o

/-- Replace one of the original spares by any visitor with the
same two records. The offer can keep the original departing high. -/
theorem Offer.substitute (p : ReflTransGen (P.Move G r K b) s t)
    (same : P.records G r y = P.records G r o.high)
    (away : y ∉ s b) (here : y ∈ t b) :
    ∃ c : P.Offer G r K s b y W, c.high = o.high := by
  by_cases mem : y ∈ o.pool
  · exact ⟨o.sibling y mem,rfl⟩
  have a := o.ready.domain
  have xu := mem_union_left o.pool o.hrow
  obtain ⟨E,d⟩ := moved_domain sel m (sink_again sink p) (sink _ p) here away
  have single := a.restrict (singleton_subset_iff.mpr xu)
  have pair := single.merge sel d same away
  have far := ((a.cur.1.1.1 b).2 _).resolve_left away
  have tr := pair.trial m sel (by simp) (o.ready.here o.hrow) (mem_insert_self ..) far
  let Q := insert y (o.pool.erase i)
  have more := a.enlarge m sel tr xu
  have sub : o.row ∪ Q ⊆ insert y (o.row ∪ o.pool) :=
    union_subset (subset_union_left.trans (subset_insert ..))
      (insert_subset_insert _ ((erase_subset ..).trans subset_union_right))
  have size : Q.card + 1 = o.row.card := by
    rw [show Q = _ from rfl,card_insert_of_notMem (show y ∉ o.pool.erase i from
      fun h => mem (mem_of_mem_erase h)),card_erase_add_one o.spare,o.ready.size]
  have rd : P.Ready G r K s b o.row o.label Q :=
    ⟨more.restrict sub,o.ready.here,insert_subset far ((erase_subset ..).trans o.ready.away),size⟩
  exact ⟨{o with pool := Q, ready := rd, spare := mem_insert_self ..},rfl⟩

/-- The row includes every occupant with the same two records,
even if the original offer was obtained from a smaller set. -/
theorem Offer.exact_row (p : ReflTransGen (P.Move G r K b) s t)
    (d : CoreAt G t b (W ∩ fixed G s b)) :
    ((t b).filter fun y => P.records G r y = P.records G r o.high) =
    ((s b).filter fun y => P.records G r y = P.records G r o.high) := by
  refine eq_of_subset_of_card_le ?_ (record_count sel p _).le
  intro y h
  obtain ⟨here,same⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨?_,same⟩
  by_contra away
  obtain ⟨c,_⟩ := o.substitute m sel sink p same away here
  exact c.away_when_live m sel sink p rfl d here

#print axioms Offer.substitute
#print axioms Offer.exact_row
end ThreeEdges.Support.Policy
