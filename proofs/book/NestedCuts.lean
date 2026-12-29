import FourInSink

/-! # Two small returns to a common row are nested -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A S R M : Finset V} {x : V}

private theorem cut_split (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    {B C : Finset V} (dis : Disjoint B C) :
    crossing G A (B ∪ C) = crossing G A B + crossing G A C := sum_union dis

/-- Uncross the two cuts by taking differences. -/
theorem difference_cuts (s : S ⊆ A) (r : R ⊆ A) :
    crossing G (S \ R) (A \ (S \ R)) + crossing G (R \ S) (A \ (R \ S)) ≤
    crossing G S (A \ S) + crossing G R (A \ R) := by
  have split {B C : Finset V} (h : B ⊆ A) :
      crossing G (B \ C) (A \ (B \ C)) =
        crossing G (B \ C) (A \ B) + crossing G (B ∩ C) (B \ C) := by
    have eq : A \ (B \ C) = (A \ B) ∪ (B ∩ C) := by
      ext i
      simp
      grind
    rw [eq,cut_split G _ (disjoint_sdiff.symm.mono_right inter_subset_left),crossing_comm G (B ∩ C)]
  have charge {B C : Finset V} (h : C ⊆ A) :
      crossing G (B \ C) (A \ B) + crossing G (C ∩ B) (C \ B) ≤ crossing G B (A \ B) := by
    have le : crossing G (C ∩ B) (C \ B) ≤ crossing G (C ∩ B) (A \ B) :=
      sum_le_sum_of_subset_of_nonneg (sdiff_subset_sdiff h Subset.rfl) (fun _ _ _ => Nat.zero_le _)
    rw [inter_comm C B] at le ⊢
    apply (Nat.add_le_add_left le _).trans
    rw [crossing_comm G (B \ C),crossing_comm G (B ∩ C),← cut_split G _
      (disjoint_sdiff.symm.mono_right inter_subset_right),sdiff_union_inter,crossing_comm]
  rw [split s,split r]
  have := charge (B := S) r
  have := charge (B := R) s
  omega

/-- A critical cut costs four, including contacts at the deleted vertex. -/
theorem cut_at_deleted (crit : CriticalOn G (insert x A)) (out : x ∉ A)
    (sub : S ⊆ A) (pos : S.Nonempty) :
    4 ≤ crossing G S (A \ S) + degIn G S x := by
  have no : x ∉ S := fun h => out (sub h)
  have h := crit.cut_sdiff (show S ⊂ insert x A from
    ⟨sub.trans (subset_insert ..),fun le => no (le (mem_insert_self ..))⟩) pos
  rw [show insert x A \ S = insert x (A \ S) by ext; simp; grind,
    crossing,sum_insert (show x ∉ A \ S from fun k => out (mem_sdiff.mp k).1),add_comm] at h
  exact h

/-- Only the places left by the common row mates can meet the two differences. -/
theorem row_budget (size : 2 ≤ M.card)
    (small : (M ∪ anchors G (S ∪ R) x).card ≤ 3) :
    degIn G (S \ R) x + degIn G (R \ S) x ≤ 1 + (M \ S).card + (M \ R).card := by
  let D := M ∩ (S ∩ R)
  have missing : M ⊆ D ∪ ((M \ S) ∪ (M \ R)) := by
    intro i hi
    simp [D,hi]
    tauto
  have lo := (card_le_card missing).trans ((card_union_le ..).trans
    (Nat.add_le_add_left (card_union_le ..) _))
  have dis : Disjoint (anchors G (S \ R) x) (anchors G (R \ S) x) :=
    disjoint_sdiff.mono ((filter_subset ..).trans sdiff_subset) (filter_subset ..)
  have sep : Disjoint D (anchors G (S \ R) x ∪ anchors G (R \ S) x) := by
    refine disjoint_union_right.mpr ⟨?_,?_⟩
    · exact disjoint_sdiff.mono (inter_subset_right.trans inter_subset_right) (filter_subset ..)
    exact disjoint_sdiff.mono (inter_subset_right.trans inter_subset_left) (filter_subset ..)
  have inc : D ∪ (anchors G (S \ R) x ∪ anchors G (R \ S) x) ⊆ M ∪ anchors G (S ∪ R) x :=
    union_subset_union inter_subset_left (union_subset
      (filter_subset_filter _ (sdiff_subset.trans subset_union_left))
      (filter_subset_filter _ (sdiff_subset.trans subset_union_right)))
  have hi := (card_le_card inc).trans small
  rw [card_union_of_disjoint sep,card_union_of_disjoint dis] at hi
  unfold degIn
  omega

/-- Both shores pay for missing row mates. Once these charges are
included, two crossing shores could supply at most seven of eight edges. -/
theorem nested_returns (crit : CriticalOn G (insert x A)) (out : x ∉ A)
    (s : S ⊆ A) (r : R ⊆ A)
    (size : 2 ≤ M.card)
    (small : (M ∪ anchors G (S ∪ R) x).card ≤ 3)
    (one : crossing G S (A \ S) + (M \ S).card ≤ 3)
    (two : crossing G R (A \ R) + (M \ R).card ≤ 3) :
    S ⊆ R ∨ R ⊆ S := by
  by_contra! no
  have left := cut_at_deleted crit out (sdiff_subset.trans s) (sdiff_nonempty.mpr no.1)
  have right := cut_at_deleted crit out (sdiff_subset.trans r) (sdiff_nonempty.mpr no.2)
  have pay := difference_cuts (G := G) s r
  have hi := row_budget size small
  omega

#print axioms nested_returns
end ThreeEdges.Support.Policy
