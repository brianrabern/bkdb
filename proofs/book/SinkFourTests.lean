import SinkOnePair

/-! # Every missed seat forces four simultaneous boundary obstructions -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.V3.Partition Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D Q C Y U H : Finset V} {v w x y z : V} {c d : V → ℕ}
variable {A B S T R : Finset V} {a : ℕ} {i j u : V}
variable {K : V → Finset V}

structure FourTests (G : SimpleGraph V) [DecidableRel G.Adj] (D Q Y : Finset V)
    (c : V → ℕ) (K : V → Finset V) : Prop where
  frame : RowFrame G D Q Y
  sub : ∀ i ∈ Q, K i ⊆ (Y \ Q) \ attached G D Q
  fail : ∀ i ∈ Q, ¬ fitsWing G (wing G D i) (K i) c
  minimal : ∀ i ∈ Q, ∀ A ⊂ K i, fitsWing G (wing G D i) A c
  budget : ∀ i ∈ Q, ∀ x ∈ K i, 4 ≤ degIn G (K i) x + toll G (wing G D i) c x

theorem RowFrame.tests (p : RowFrame G D Q Y)
    (old : FourOn G (attached G D Q) c)
    (mono : ∀ z ∈ Q.biUnion (anchors G D), c z = a)
    (no : ∀ d, FourOn G (Y \ Q) d → ¬ ∀ z ∈ Q.biUnion (anchors G D), d z = a) :
    ∃ K, FourTests G D Q Y c K := by
  have bad (i) (k : i ∈ Q) : ¬ fitsWing G (wing G D i) ((Y \ Q) \ attached G D Q) c := by
    rintro ⟨d,f,l⟩
    obtain ⟨e,h,m⟩ := p.one_pair old k (fun _ j => mono _ (mem_biUnion.mpr ⟨i,k,j⟩)) f l
    exact no e h m
  choose! K sub fail minimal budget using fun i k => wing_minimal (bad i k)
  exact ⟨K,p,sub,fail,minimal,budget⟩

def testSet (Q : Finset V) (K : V → Finset V) (x : V) := Q.filter fun i => x ∈ K i

namespace FourTests
local notation "E" => ((Y \ Q) \ attached G D Q)
variable (p : FourTests G D Q Y c K)
include p

/-- One partial colouring hits all four tests. Any blanks and any
exterior ends of clashes can be placed in S. -/
theorem hit (col : FourOn G (E \ S) d)
    (ok : ∀ v ∈ attached G D Q, ∀ y ∈ E \ S, G.Adj v y → c v ≠ d y) :
    Q ⊆ S.biUnion (testSet Q K) := by
  intro i k
  by_contra n
  have sub : K i ⊆ E \ S := fun y l => mem_sdiff.mpr ⟨p.sub i k l,
    fun g => n (mem_biUnion.mpr ⟨y,g,mem_filter.mpr ⟨k,l⟩⟩)⟩
  exact p.fail i k ⟨d,⟨fun _ l => col.bound _ (sub l),
    fun _ l _ h => col.valid _ (sub l) _ (sub h)⟩,fun _ l _ h => ok _ (wing_sub k l) _ (sub h)⟩

theorem total (x : V) (A : Finset V) (sub : A ⊆ Q) :
    (∑ i ∈ A, toll G (wing G D i) c x) ≤ degIn G (attached G D Q) x := by
  let F i := anchors G (wing G D i) x
  have dis : (A : Set V).PairwiseDisjoint F := fun _ k _ l n =>
    (p.frame.disjoint_wings (sub k) (sub l) n).mono (filter_subset ..) (filter_subset ..)
  have inc : A.biUnion F ⊆ anchors G (attached G D Q) x := by
    intro v k
    obtain ⟨i,j,l⟩ := mem_biUnion.mp k
    exact mem_anchors.mpr ⟨wing_sub (sub j) (mem_anchors.mp l).1,(mem_anchors.mp l).2⟩
  have h := card_le_card inc
  rw [card_biUnion dis] at h
  exact (sum_le_sum fun _ _ => card_image_le).trans h

theorem loss (x : V) :
    (∑ y ∈ anchors G E x, (testSet Q K x \ testSet Q K y).card) +
      4 * (testSet Q K x).card ≤ degIn G E x * (testSet Q K x).card +
        degIn G (attached G D Q) x := by
  let M := testSet Q K x
  have sub : M ⊆ Q := filter_subset ..
  have one (i) (k : i ∈ M) :
      (∑ y ∈ anchors G E x, if i ∈ testSet Q K y then 0 else (1 : ℕ)) + 4 ≤
        degIn G E x + toll G (wing G D i) c x := by
    have inc : anchors G (K i) x ⊆ anchors G E x := filter_subset_filter _ (p.sub _ (sub k))
    have eq : (anchors G E x).filter (fun y => i ∉ testSet Q K y) =
        anchors G E x \ anchors G (K i) x := by
      ext y
      simp only [mem_filter,mem_sdiff,mem_anchors,testSet,sub k,true_and]
      tauto
    simp only [← ite_not (i ∈ testSet Q K _),← sum_filter,sum_const,
      smul_eq_mul,mul_one,eq]
    have a := card_sdiff_add_card_eq_card inc
    have b := p.budget i (sub k) x (mem_filter.mp k).2
    unfold degIn at *
    omega
  have g := sum_le_sum one
  rw [sum_add_distrib,sum_add_distrib,sum_comm] at g
  simp only [sum_const,smul_eq_mul] at g
  have eq (y) : (∑ i ∈ M, if i ∈ testSet Q K y then 0 else (1 : ℕ)) =
      (M \ testSet Q K y).card := by
    simp only [← ite_not (_ ∈ testSet Q K y),← sum_filter,sum_const,smul_eq_mul,mul_one]
    exact congrArg card (by ext; simp)
  simp_rw [eq] at g
  rw [Nat.mul_comm _ 4,Nat.mul_comm _ (degIn G E x)] at g
  exact g.trans (Nat.add_le_add_left (p.total x M sub) _)

end FourTests
end ThreeEdges.Support.Policy
