import Six.Ledger

/-! # Degree-six vertices required by the high graph -/
open Finset
namespace BK9.Six
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {J R : Finset V}

def saturated (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  univ.filter fun v => G.degree v = 6

namespace Ledger
variable (w : Ledger G J R)

theorem destination {D : Finset V} (i : D ∈ w.destinations) :
    Piece G R D ∧ 4 ≤ D.card ∧ ∀ p ∈ D, G.degree p = 6 := by
  obtain ⟨t,j,rfl⟩ := mem_image.mp i
  have h := w.book t j
  exact ⟨h.back w.d w.free,h.dst.large,h.dst.sat⟩

theorem right :
    4 * (highs G J).card + 4 * w.destinations.card ≤ (saturated G ∩ R).card := by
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
  have sub : (highs G J).biUnion w.path ∪ w.destinations.biUnion id ⊆ saturated G ∩ R := by
    intro p hp
    rcases mem_union.mp hp with h|h
    · obtain ⟨x,hx,m⟩ := mem_biUnion.mp h
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(w.act x hx).sat _ m⟩,(w.act x hx).piece.sub m⟩
    obtain ⟨D,j,l⟩ := mem_biUnion.mp h
    obtain ⟨c,_,s⟩ := w.destination j
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,s _ l⟩,c.sub l⟩
  have l := card_le_card sub
  rw [card_union_of_disjoint dis,card_biUnion ds,card_biUnion dt] at l
  apply le_trans _ l
  apply Nat.add_le_add
  · simpa [mul_comm] using (sum_le_sum (s := highs G J) fun x hx => (w.act x hx).large)
  simpa [mul_comm] using (sum_le_sum (s := w.destinations) fun _ i => (w.destination i).2.1)

theorem left : (highs G J).card + w.M.card ≤ (saturated G ∩ J).card := by
  rw [← card_union_of_disjoint w.split]
  apply card_le_card
  intro p hp
  rcases mem_union.mp hp with h|h
  · have a := w.act p h
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,a.ring.sat p a.ring.root⟩,a.high.1⟩
  have a := w.book p h
  exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,a.dst.ring.sat p a.dst.ring.root⟩,
    (a.profile w.d w.free).1⟩

include w in
theorem total : 5 * (highs G J).card + 14 * links G J ≤ (saturated G).card := by
  have i := w.best.1.1.1
  have j : Disjoint (saturated G ∩ J) (saturated G ∩ R) :=
    disjoint_left.mpr fun _ u v => disjoint_left.mp i (mem_inter.mp u).2 (mem_inter.mp v).2
  have sub : (saturated G ∩ J) ∪ (saturated G ∩ R) ⊆ saturated G :=
    union_subset inter_subset_left inter_subset_left
  have m := card_le_card sub
  rw [card_union_of_disjoint j] at m
  have := w.left
  have := w.right
  have := w.size
  have := w.paths
  omega

end Ledger

/-- If there are h highs and m edges between them, a minimum partition
forces at least 5h + 28m vertices of degree six in the original graph. -/
theorem count_sixes (d : ∀ v, G.degree v ≤ 6) (free : G.CliqueFree 3) (b : Best G J R) :
    5 * (highs G J).card + 14 * links G J ≤ (saturated G).card := by
  cases isEmpty_or_nonempty V with
  | inl _ =>
    have e : highs G J = ∅ := eq_empty_of_forall_notMem fun i _ => isEmptyElim i
    simp [links,e]
  | inr _ =>
    obtain ⟨w⟩ := ledger d free b
    exact w.total

end BK9.Six
