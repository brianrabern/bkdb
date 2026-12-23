import Partition.Sparse
import Partition.Holes
import CriticalWitness

/-! # A353 v2 IV §1. Cost of contacts to a connected remainder -/

namespace BK9.V3.Partition

open Finset

variable {V : Type*} [DecidableEq V] {G J : SimpleGraph V}
  {A B C S W : Finset V} {x : V}

theorem lost_touches (h : C ∈ lost G S x) : ∃ y ∈ C, G.Adj x y := by
  obtain ⟨old, gone⟩ := mem_sdiff.mp h
  obtain ⟨sub, tree, closed⟩ := mem_counted.mp old
  by_contra! miss
  apply gone
  refine mem_counted.mpr ⟨sub.trans (subset_insert _ _), tree, ?_⟩
  intro y hy z hz e
  rcases mem_insert.mp hz with rfl | h
  · exact (miss y hy e.symm).elim
  exact closed y hy z h e

omit [DecidableEq V] in
theorem conn_in_closed (conn : ConnOn J W) (le : J ≤ G) (sub : W ⊆ S)
    (cl : Closed G S C) (hit : ¬ Disjoint C W) : W ⊆ C := by
  obtain ⟨v, vc, vw⟩ := not_disjoint_iff.mp hit
  intro u uw
  have path := conn v vw u uw
  clear uw
  induction path with
  | refl => exact vc
  | tail _ edge ih => exact cl _ ih _ (sub edge.2) (le edge.1)

variable [DecidableRel G.Adj]

/-- Each old counted component disjoint from W and lost at insertion
accounts for at least one distinct external contact. -/
theorem far_bound (sub : W ⊆ S) (U : Finset (Finset V)) (old : U ⊆ lost G S x)
    (far : ∀ C ∈ U, Disjoint C W) :
    U.card + degIn G W x ≤ degIn G S x := by
  have pick (C : Finset V) (hc : C ∈ U) : ∃ y ∈ C, G.Adj x y := lost_touches (old hc)
  classical
  rcases isEmpty_or_nonempty V with empty | nonempty
  · exact (empty.false x).elim
  choose! f member adj using pick
  have before (C : Finset V) (hc : C ∈ U) : C ∈ counted G S := (mem_sdiff.mp (old hc)).1
  have le : U.card ≤ (anchors G S x \ anchors G W x).card := by
    apply card_le_card_of_injOn f
    · intro C hc
      have mem := member C hc
      exact mem_sdiff.mpr ⟨mem_anchors.mpr ⟨(mem_counted.mp (before C hc)).1 mem, adj C hc⟩,
        fun h => disjoint_left.mp (far C hc) mem (mem_anchors.mp h).1⟩
    intro C hc D hd eq
    exact counted_unique (before C hc) (before D hd) (member C hc) (eq.symm ▸ member D hd)
  have inc : anchors G W x ⊆ anchors G S x := filter_subset_filter _ sub
  unfold degIn
  exact (Nat.add_le_add_right le _).trans (card_sdiff_add_card_eq_card inc).le

/-- General insertion comparison. The error of one comes from the unique
possible counted component containing the connected set W. -/
theorem connected_gain (fresh : x ∉ S) (conn : ConnOn J W) (le : J ≤ G)
    (sub : W ⊆ S) (nonempty : W.Nonempty) :
    cost G S + degIn G W x ≤ cost G (insert x S) + 1 := by
  classical
  let near (C : Finset V) := ¬ Disjoint C W
  have atMost : ((lost G S x).filter near).card ≤ 1 := by
    apply card_le_one.mpr
    intro C hc D hd
    obtain ⟨lc, hitc⟩ := mem_filter.mp hc
    obtain ⟨ld, hitd⟩ := mem_filter.mp hd
    have c := (mem_sdiff.mp lc).1
    have d := (mem_sdiff.mp ld).1
    obtain ⟨w, hw⟩ := nonempty
    exact counted_unique c d
      (conn_in_closed conn le sub (mem_counted.mp c).2.2 hitc hw)
      (conn_in_closed conn le sub (mem_counted.mp d).2.2 hitd hw)
  have far := far_bound (G := G) (x := x) sub ((lost G S x).filter fun C => ¬ near C)
    (filter_subset _ _) (fun _ h => not_not.mp (mem_filter.mp h).2)
  have parts := card_filter_add_card_filter_not (s := lost G S x) near
  have eq := balance G S x
  unfold cost
  rw [edges_insert fresh]
  omega

theorem uncounted_gain (fresh : x ∉ S) (sub : W ⊆ S)
    (far : ∀ C ∈ counted G S, Disjoint C W) :
    cost G S + degIn G W x ≤ cost G (insert x S) := by
  have bound := far_bound sub (lost G S x) (Subset.refl _)
    (fun _ h => far _ (mem_sdiff.mp h).1)
  have eq := balance G S x
  unfold cost
  rw [edges_insert fresh]
  omega

end BK9.V3.Partition
