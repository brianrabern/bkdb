import Six.Count

/-! # Order bound from the two sides of the cut -/
open Finset
open BK9.K6Free (degIn_insert_of_notMem)
namespace BK9.Six
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {J R T A B : Finset V} {x : V}

/-- A path used in any state, when still a component of R, sends
at least eighteen edges to J. -/
theorem path_cut (o : Opt G J R) (p : Piece G R T) (a : Active G A B x T)
    (d : ∀ v, G.degree v ≤ 6) : 18 ≤ ∑ v ∈ T, degIn G J v := by
  have k : ∀ v ∈ T, degIn G J v = 4 + if G.Adj x v then 1 else 0 := by
    intro v hv
    have eq : anchors G R v = anchors G T v := by
      refine Subset.antisymm (fun i hi => ?_) (filter_subset_filter _ p.sub)
      obtain ⟨l,m⟩ := mem_anchors.mp hi
      exact mem_anchors.mpr ⟨p.closed v hv i l m,m⟩
    have i := a.ring.odd.2.2.2 v (mem_insert_of_mem hv)
    rw [degIn_insert_of_notMem a.notT] at i
    have l := degIn_union (G := G) o.1.1 v
    rw [o.1.2.1,degIn_univ,a.sat v hv] at l
    have u : degIn G R v = degIn G T v := congrArg card eq
    simp only [G.adj_comm x v]
    omega
  have n : (T.filter (G.Adj x)).card = 2 := by
    have eq : anchors G B x = T.filter (G.Adj x) := by
      refine Subset.antisymm (fun i hi => ?_) (filter_subset_filter _ a.piece.sub)
      obtain ⟨l,m⟩ := mem_anchors.mp hi
      exact mem_filter.mpr ⟨a.sees l m,m⟩
    rw [← eq]
    exact two d a.opt a.high
  rw [sum_congr rfl k,sum_add_distrib,sum_const,smul_eq_mul,← card_filter,n]
  have := a.large
  omega

namespace Ledger
variable (w : Ledger G J R)

theorem lower_cut :
    18 * (highs G J).card + 18 * w.destinations.card ≤ ∑ v ∈ R, degIn G J v := by
  have ds : Set.PairwiseDisjoint (↑(highs G J) : Set V) w.path :=
    fun x hx y hy n => (w.act x hx).private_path w.d w.free (w.act y hy) n
  have dt : Set.PairwiseDisjoint (↑w.destinations : Set (Finset V)) id := by
    intro D i E j n
    exact disjoint_left.mpr fun _ u v => n ((w.destination i).1.eq (w.destination j).1 u v)
  have dis : Disjoint ((highs G J).biUnion w.path) (w.destinations.biUnion id) := by
    refine disjoint_left.mpr fun p h k => ?_
    obtain ⟨x,hx,m⟩ := mem_biUnion.mp h
    obtain ⟨D,j,l⟩ := mem_biUnion.mp k
    obtain ⟨t,i,rfl⟩ := mem_image.mp j
    exact disjoint_left.mp ((w.book t i).unused w.d w.free (w.act x hx)) m l
  have sub : (highs G J).biUnion w.path ∪ w.destinations.biUnion id ⊆ R :=
    union_subset (biUnion_subset.mpr fun x hx => (w.act x hx).piece.sub)
      (biUnion_subset.mpr fun _ i => (w.destination i).1.sub)
  apply le_trans _ (sum_le_sum_of_subset sub)
  rw [sum_union dis,sum_biUnion ds,sum_biUnion dt]
  apply Nat.add_le_add
  · simpa [mul_comm] using sum_le_sum (s := highs G J)
      (fun x hx => path_cut w.best.1 (w.act x hx).piece (w.act x hx) w.d)
  have b : ∀ D ∈ w.destinations, 18 ≤ ∑ v ∈ D, degIn G J v := by
    intro D i
    obtain ⟨t,j,rfl⟩ := mem_image.mp i
    exact path_cut w.best.1 ((w.book t j).back w.d w.free) (w.book t j).dst w.d
  simpa [mul_comm] using sum_le_sum b

theorem upper_cut :
    (∑ v ∈ R, degIn G J v) + 4 * (highs G J).card + 3 * w.M.card ≤ 6 * J.card := by
  have sub : highs G J ∪ w.M ⊆ J := by
    intro v hv
    rcases mem_union.mp hv with h|h
    · exact (mem_highs.mp h).1
    exact ((w.book v h).profile w.d w.free).1
  have l := sum_le_sum_of_subset (f := degIn G J) sub
  rw [sum_union w.split,sum_const_nat (m := 4) (fun _ h => (mem_highs.mp h).2),
    sum_const_nat (m := 3) (fun v h => ((w.book v h).profile w.d w.free).2.2.2)] at l
  have j := sum_le_sum (s := J) (fun v _ => bound w.d w.best.1 v)
  rw [sum_add_distrib,sum_const,smul_eq_mul,incidence G J R] at j
  omega

include w in
theorem order : 46 * (highs G J).card + 117 * links G J ≤ 6 * Fintype.card V := by
  have p := (w.right.trans (card_le_card inter_subset_right))
  have a := w.lower_cut
  have b := w.upper_cut
  have := w.size
  have := w.paths
  have k := card_union_of_disjoint w.best.1.1.1
  rw [w.best.1.1.2.1,card_univ] at k
  omega

end Ledger
end BK9.Six
