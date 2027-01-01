import SinkFourTests

/-! # When a test can stop at an exterior vertex -/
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
include p

theorem seats (x : V) (small : degIn G E x ≤ 3)
    (cap : degIn G (Y \ Q) x ≤ 5) :
    (M x).card ≤ 2 ∧ (2 ≤ (M x).card →
      degIn G E x = 3 ∧ degIn G U₀ x = 2 ∧
      ∀ y ∈ E, G.Adj x y → M x ⊆ M y) := by
  have u : U₀ ⊆ Y \ Q := (filter_subset ..).trans p.frame.sub
  rw [← union_sdiff_of_subset u,degIn_union disjoint_sdiff] at cap
  have h := p.loss x
  have le : degIn G E x * (M x).card ≤ 3 * (M x).card := Nat.mul_le_mul_right _ small
  have few : (M x).card ≤ 2 := by
    by_contra! big
    have := Nat.mul_le_mul_right 3 small
    have n : (4 - degIn G E x) * 3 ≤ (4 - degIn G E x) * (M x).card :=
      Nat.mul_le_mul_left _ big
    rw [Nat.sub_mul,Nat.sub_mul] at n
    omega
  refine ⟨few,fun b => ?_⟩
  have eq := le_antisymm few b
  rw [eq] at h
  refine ⟨by omega,by omega,fun y j e => ?_⟩
  have l := single_le_sum (f := fun v => (M x \ M v).card)
    (fun _ _ => Nat.zero_le _) (show y ∈ anchors G E x from mem_anchors.mpr ⟨j,e⟩)
  exact sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))

/-- Losing even one test to a neighbour uses every available edge
on the side. All the contacts in U go to this one wing and their
colours are distinct. -/
theorem stop (xi : i ∈ M x) (ye : y ∈ E) (edge : G.Adj x y) (miss : i ∉ M y)
    (cap : degIn G (Y \ Q) x ≤ 5) :
    degIn G (Y \ Q) x = 5 ∧ anchors G U₀ x = anchors G (wing G D i) x ∧
    Set.InjOn c ↑(anchors G U₀ x) := by
  obtain ⟨k,l⟩ := mem_filter.mp xi
  have n : y ∉ K i := fun h => miss (mem_filter.mpr ⟨k,h⟩)
  have sub : K i ⊆ (E).erase y := fun _ j => mem_erase.mpr
    ⟨fun e => n (e ▸ j),p.sub _ k j⟩
  have loss := lt_of_le_of_lt (degIn_mono (G := G) sub x) (degIn_erase_lt ye edge)
  have b := p.budget _ k x l
  have u : U₀ ⊆ Y \ Q := (filter_subset ..).trans p.frame.sub
  have sum := degIn_union (G := G) (disjoint_sdiff (s := U₀) (t := Y \ Q)) x
  rw [union_sdiff_of_subset u] at sum
  have inc : anchors G (wing G D i) x ⊆ anchors G U₀ x :=
    filter_subset_filter _ (wing_sub k)
  have le : toll G (wing G D i) c x ≤ degIn G (wing G D i) x := card_image_le
  have g := degIn_mono (G := G) (wing_sub (G := G) (D := D) k) x
  have eq := eq_of_subset_of_card_le inc
    (show degIn G U₀ x ≤ degIn G (wing G D i) x by omega)
  refine ⟨by omega,eq.symm,?_⟩
  rw [← eq]
  exact card_image_iff.mp (show toll G (wing G D i) c x = degIn G (wing G D i) x by omega)

theorem through (walk : Reach G A x y) (sub : A ⊆ E) (k : x ∈ A)
    (low : ∀ v ∈ A, degIn G (Y \ Q) v ≤ 4 ∨ degIn G E v ≤ 3)
    (cap : ∀ v ∈ A, degIn G (Y \ Q) v ≤ 5)
    (two : 2 ≤ (M x).card) : M x ⊆ M y := by
  induction walk with
  | refl => exact Subset.rfl
  | @tail u v path edge ih =>
    have j := Reach.mem path k
    apply ih.trans
    rcases low _ j with h|h
    · intro i l
      by_contra n
      have := (p.stop l (sub edge.2) edge.1 n (cap _ j)).1
      omega
    exact ((p.seats _ h (cap _ j)).2 (two.trans (card_le_card ih))).2.2 _ (sub edge.2) edge.1

end FourTests
end ThreeEdges.Support.Policy
