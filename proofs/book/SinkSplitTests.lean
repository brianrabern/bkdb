import SinkTestFlow

/-! # Two uncovered exterior vertices force two disjoint pairs of tests -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.V3.Partition Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D Q C Y U H : Finset V} {v w x y z : V} {c d : V → ℕ}
variable {A B S T R : Finset V} {a : ℕ} {i j u : V}
variable {K : V → Finset V}

namespace FourTests
local notation "E" => ((Y \ Q) \ attached G D Q)
local notation "M" => (testSet Q K)
local notation "U₀" => (attached G D Q)
variable (p : FourTests G D Q Y c K)
    (cap : ∀ v ∈ ((Y \ Q) \ attached G D Q), degIn G (Y \ Q) v ≤ 5)

include p cap

theorem halves (hit : Q ⊆ M x ∪ M y) (xe : x ∈ E) (ye : y ∈ E)
    (lo : degIn G E x ≤ 3) (hi : degIn G E y ≤ 3) :
    (M x).card = 2 ∧ (M y).card = 2 ∧ Disjoint (M x) (M y) ∧
    degIn G E x = 3 ∧ degIn G E y = 3 ∧ degIn G U₀ x = 2 ∧ degIn G U₀ y = 2 := by
  obtain ⟨l,f⟩ := p.seats _ lo (cap _ xe)
  obtain ⟨h,g⟩ := p.seats _ hi (cap _ ye)
  have n := card_le_card hit
  rw [p.frame.size] at n
  have eq := card_union_add_card_inter (M x) (M y)
  obtain ⟨a,b,_⟩ := f (by omega)
  obtain ⟨i,j,_⟩ := g (by omega)
  exact ⟨by omega,by omega,disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega)),a,i,b,j⟩

/-- Each source feeds the two tests it carries, once each. -/
theorem one_each (xe : x ∈ E) (lo : degIn G E x ≤ 3) (two : (M x).card = 2)
    (k : i ∈ M x) : degIn G (wing G D i) x = 1 := by
  obtain ⟨l,h,_⟩ := (p.seats _ lo (cap _ xe)).2 two.ge
  obtain ⟨j,g,n⟩ := exists_mem_ne (show 1 < (M x).card by omega) i
  have need (t) (m : t ∈ M x) : 1 ≤ degIn G (wing G D t) x := by
    obtain ⟨r,b⟩ := mem_filter.mp m
    have z := p.budget _ r x b
    have := degIn_mono (G := G) (p.sub _ r) x
    have w : toll G (wing G D t) c x ≤ degIn G (wing G D t) x := card_image_le
    omega
  have ik := (mem_filter.mp k).1
  have jg := (mem_filter.mp g).1
  have inc : wing G D j ∪ wing G D i ⊆ U₀ := union_subset (wing_sub jg) (wing_sub ik)
  have b := degIn_mono (G := G) inc x
  rw [degIn_union (p.frame.disjoint_wings jg ik n),h] at b
  have := need i k
  have := need j g
  omega

/-- This applies to a whole connected set of possible sources. A
vertex carrying two tests passes both along the entire region. -/
theorem thin (hit : Q ⊆ S.biUnion M) (sa : S ⊆ A) (sub : A ⊆ E)
    (low : ∀ v ∈ A, degIn G (Y \ Q) v ≤ 4 ∨ degIn G E v ≤ 3)
    (small : ∀ v ∈ S, degIn G E v ≤ 3) (cn : ConnOn G A) :
    4 ≤ S.card := by
  have bound (v) (k : v ∈ S) : (M v).card ≤ 1 := by
    by_contra! two
    have eq (y) (j : y ∈ S) : M y ⊆ M v := by
      have l := p.through (cn v (sa k) y (sa j)) sub (sa k) low
        (fun _ l => cap _ (sub l)) two
      exact (eq_of_subset_of_card_le l
        ((p.seats _ (small _ j) (cap _ (sub (sa j)))).1.trans two)).ge
    have inc : Q ⊆ M v := by
      intro i m
      obtain ⟨y,j,h⟩ := mem_biUnion.mp (hit m)
      exact eq y j h
    have n := card_le_card inc
    have := (p.seats _ (small _ k) (cap _ (sub (sa k)))).1
    rw [p.frame.size] at n
    omega
  rw [← p.frame.size]
  exact (card_le_card hit).trans (card_biUnion_le.trans
    ((sum_le_sum bound).trans (by simp)))

theorem split_path (hit : Q ⊆ M x ∪ M y) (sub : A ⊆ E)
    (ax : x ∈ A) (ay : y ∈ A) (lo : degIn G E x ≤ 3) (hi : degIn G E y ≤ 3)
    (walk : Reach G A x y) :
    ∃ v ∈ A, degIn G E v ≥ 4 ∧ degIn G (Y \ Q) v = 5 := by
  obtain ⟨two,_,dis,_⟩ := p.halves cap hit (sub ax) (sub ay) lo hi
  by_contra! no
  have low (v) (k : v ∈ A) : degIn G (Y \ Q) v ≤ 4 ∨ degIn G E v ≤ 3 := by
    have := cap _ (sub k)
    have := no _ k
    omega
  have h := p.through walk sub ax low (fun _ l => cap _ (sub l)) two.ge
  obtain ⟨i,k⟩ := card_pos.mp (show 0 < (M x).card by omega)
  exact disjoint_left.mp dis k (h k)

end FourTests
end ThreeEdges.Support.Policy
