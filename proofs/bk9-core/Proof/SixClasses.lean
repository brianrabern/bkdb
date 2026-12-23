import LargeFive
import TripleContacts

/-! # A353 v2 III §2, classification of the six-clique classes -/

open Finset
namespace BK9.V3.Tips
open Reverse BK9.F.Parts

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {X A B : Finset V}

def HasSeven (G : SimpleGraph V) (X : Finset V) : Prop := ∃ Q ⊆ X, G.IsNClique 7 Q

def WithSeven (G : SimpleGraph V) (X : Finset V) : Prop :=
  G.IsNClique 7 X ∨ G.IsNClique 8 X ∨
    ∃ (K : Finset V) (b w : V), K.card = 6 ∧ Display G K b w ∧ X = K ∪ {b,w}

def WithoutSeven (G : SimpleGraph V) (X : Finset V) : Prop :=
  G.IsNClique 6 X ∨
    (∃ (K : Finset V) (b w : V), K.card = 5 ∧ Display G K b w ∧ X = K ∪ {b,w}) ∨
    ∃ K Y, Triple G K Y ∧ X = K ∪ Y

omit [Fintype V] [DecidableRel G.Adj] in
theorem pair_shape {K Y : Finset V} (core : CliqueOn G K) (size : 4 ≤ K.card)
    (ind : Indep G Y) (join : ∀ y ∈ Y, ∀ v ∈ K, G.Adj y v)
    (two : Y.card = 2) : ∃ b w, Display G K b w ∧ Y = {b,w} := by
  obtain ⟨b, w, ne, eq⟩ := card_eq_two.mp two
  have i : b ∈ Y := by rw [eq]; simp
  have j : w ∈ Y := by rw [eq]; simp
  exact ⟨b, w, ⟨core, size, ne, ind b i w j, join _ i, join _ j⟩, eq⟩

/-- Classify the union of the sixes according to the presence of a seven. -/
theorem classify_sixes (m : Minimum G) (piece : Piece G X) :
    (HasSeven G X ∧ WithSeven G X) ∨ (¬ HasSeven G X ∧ WithoutSeven G X) := by
  let K := keys G X
  let Y := X \ K
  have sub : K ⊆ X := fun _ i => (mem_keys.mp i).1
  have split : X = K ∪ Y := by rw [union_comm]; exact (sdiff_union_of_subset sub).symm
  have sz : Y.card + K.card = X.card := card_sdiff_add_card_eq_card sub
  have lo : 5 ≤ K.card := piece.key_count m
  have hi := piece.size m
  have core : CliqueOn G K := keys_clique G X
  have only (y) (i : y ∈ Y) : ¬ Key G X y :=
    fun h => (mem_sdiff.mp i).2 (mem_keys.mpr ⟨(mem_sdiff.mp i).1, h⟩)
  have ind : Indep G Y := fun u i v j =>
    piece.tips m (mem_sdiff.mp i).1 (mem_sdiff.mp j).1 (only u i) (only v j)
  have join (y) (i : y ∈ Y) (v) (j : v ∈ K) : G.Adj y v :=
    (mem_keys.mp j).2 y (mem_sdiff.mp i).1 (fun e => (mem_sdiff.mp i).2 (e.symm ▸ j))
  have small (h : K.card ≤ 5) : ¬ HasSeven G X := by
    rintro ⟨Q, q, cl⟩
    have lim := piece.one m q (fun _ i _ j => cl.isClique i j)
    have n := le_card_sdiff K Q
    rw [cl.card_eq] at n
    change (Q \ K).card ≤ 1 at lim
    omega
  rcases Y.eq_empty_or_nonempty with e | ⟨y, hy⟩
  · have eq : X = K := by simpa [e] using split
    have cl : G.IsNClique X.card X := by
      rw [eq]
      exact ⟨fun _ i _ j => core _ i _ j, rfl⟩
    obtain ⟨A, a, six⟩ := piece.six
    have lb := card_le_card a
    rw [six.card_eq] at lb
    by_cases big : 7 ≤ X.card
    · obtain ⟨Q, q, c⟩ := exists_subset_card_eq big
      refine .inl ⟨⟨Q, q, ⟨fun _ i _ j => cl.isClique (q i) (q j), c⟩⟩, ?_⟩
      by_cases n : X.card = 7
      · exact .inl ⟨cl.isClique, n⟩
      · exact .inr (.inl ⟨cl.isClique, by omega⟩)
    · refine .inr ⟨?_, .inl ⟨cl.isClique, by omega⟩⟩
      rintro ⟨Q, q, c⟩
      exact big (c.card_eq.ge.trans (card_le_card q))
  have n : 2 ≤ Y.card := piece.two_tips (mem_sdiff.mp hy).1 (only y hy)
  by_cases six : K.card = 6
  · obtain ⟨b, w, d, pair⟩ := pair_shape core (by omega) ind join (by omega)
    have q : G.IsNClique 6 K := ⟨fun _ i _ j => core _ i _ j, six⟩
    exact .inl ⟨⟨_, insert_subset (mem_sdiff.mp hy).1 sub, q.insert (join y hy)⟩,
      .inr (.inr ⟨K, b, w, six, d, by rw [← pair]; exact split⟩)⟩
  have five : K.card = 5 := by omega
  refine .inr ⟨small five.le, .inr ?_⟩
  by_cases two : Y.card = 2
  · obtain ⟨b, w, d, pair⟩ := pair_shape core (by omega) ind join two
    exact .inl ⟨K, b, w, five, d, by rw [← pair]; exact split⟩
  · exact .inr ⟨K, Y, ⟨⟨fun _ i _ j => core _ i _ j, five⟩, by omega, ind, join⟩, split⟩


/-- When two sixes meet in four, their union contains a seven. -/
theorem seven_of_four (m : Minimum G) (h : G.IsNClique 6 A) (k : G.IsNClique 6 B)
    (four : (A ∩ B).card = 4) : HasSeven G (A ∪ B) := by
  have hit : Hit A B := by
    intro d
    rw [disjoint_iff_inter_eq_empty.mp d, card_empty] at four
    contradiction
  have p : Piece G (part G A) := ⟨_, h, rfl⟩
  have a : A ⊆ part G A := self h
  have b : B ⊆ part G A := by rw [part_eq m h k hit]; exact self k
  have n := card_union_add_card_inter A B
  rw [four, h.card_eq, k.card_eq] at n
  have eq := eq_of_subset_of_card_le (union_subset a b) (by have := p.size m; omega)
  rw [eq]
  by_contra none
  let K := keys G (part G A)
  have core : 5 ≤ K.card := p.key_count m
  have at_most : K.card ≤ 5 := by
    by_contra! many
    obtain ⟨T, sub, six⟩ := exists_subset_card_eq (show 6 ≤ K.card from many)
    have ins : T ⊆ part G A := fun _ i => (mem_keys.mp (sub i)).1
    have large : (part G A).card = 8 := by rw [← eq]; omega
    obtain ⟨v, i, j⟩ := exists_mem_notMem_of_card_lt_card
      (show T.card < (part G A).card by omega)
    have q : G.IsNClique 6 T :=
      ⟨fun _ r _ s => keys_clique G _ _ (sub r) _ (sub s), six⟩
    exact none ⟨_, insert_subset i ins, q.insert (fun t ht =>
      (mem_keys.mp (sub ht)).2 v i (fun e => j (e.symm ▸ ht)))⟩
  have included (C) (c : G.IsNClique 6 C) (i : C ⊆ part G A) : K ⊆ C := by
    have h1 := p.one m i (fun _ r _ s => c.isClique r s)
    have h2 := card_sdiff_add_card_inter C K
    rw [c.card_eq] at h2
    change (C \ K).card ≤ 1 at h1
    have e := eq_of_subset_of_card_le (show C ∩ K ⊆ K from inter_subset_right) (by omega)
    exact e ▸ inter_subset_left
  have v := card_le_card (subset_inter (included A h a) (included B k b))
  omega

end BK9.V3.Tips
