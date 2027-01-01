import ShoreTouch
import NestedCuts

/-! # Deleting a vertex of degree at most five leaves at most one two-edge cut -/
namespace ThreeEdges.Palette
open Finset SimpleGraph BK9 BK9.V3
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A B M S : Finset V} {x : V} {c : V → ℕ} {n : ℕ}

open ThreeEdges.Support.Policy
variable (crit : CriticalOn G (insert x S)) (out : x ∉ S) (cap : degIn G S x ≤ 5)

private theorem cheap {d : ℕ} (lo : 2 ≤ d) (hi : d ≤ 3) : 2 < d * (4 - d) := by
  interval_cases d <;> decide

include crit out cap

/-- Two disjoint shores of cost two have to cover the deletion. -/
theorem two_ends (a : A ⊆ S) (b : B ⊆ S) (ab : Disjoint A B)
    (left : A.Nonempty) (right : B.Nonempty)
    (ca : crossing G A (S \ A) ≤ 2) (cb : crossing G B (S \ B) ≤ 2) :
    S = A ∪ B := by
  let M := S \ (A ∪ B)
  have de := degIn_union (G := G) (disjoint_sdiff (s := A ∪ B) (t := S)) x
  rw [union_sdiff_of_subset (union_subset a b),degIn_union ab] at de
  change degIn G S x = degIn G A x + degIn G B x + degIn G M x at de
  have da := cut_at_deleted crit out a left
  have db := cut_at_deleted crit out b right
  have sep : ¬ ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v := by
    intro no
    obtain ⟨f,p⟩ := crit.colour_proper (ssubset_insert out)
    have lt := touch (c := f) crit.bad out p ab a b
      (ca.trans_lt (cheap (by omega) (by omega)))
      (cb.trans_lt (cheap (by omega) (by omega))) no
    omega
  push Not at sep
  obtain ⟨u,k,v,l,e⟩ := sep
  have edge : 0 < crossing G A B := by
    rw [← card_cutEdges]
    exact card_pos.mpr ⟨(u,v),mem_cutEdges.mpr ⟨k,l,e⟩⟩
  by_contra ne
  have pos : M.Nonempty := sdiff_nonempty.mpr (fun h => ne (Subset.antisymm h (union_subset a b)))
  have dm := cut_at_deleted crit out (sdiff_subset (s := S) (t := A ∪ B)) pos
  have ma : Disjoint A M := disjoint_sdiff.mono_left subset_union_left
  have mb : Disjoint B M := disjoint_sdiff.mono_left subset_union_right
  have split (D : Finset V) {E F : Finset V} (h : Disjoint E F) :
      crossing G D (E ∪ F) = crossing G D E + crossing G D F := sum_union h
  have eq : S \ A = B ∪ M := by
    ext z
    have hz : z ∈ A → z ∉ B := fun k => Finset.disjoint_left.mp ab k
    have := fun h : z ∈ B => b h
    simp [M]; tauto
  have eq' : S \ B = A ∪ M := by
    ext z
    have hz : z ∈ A → z ∉ B := fun k => Finset.disjoint_left.mp ab k
    have := fun h : z ∈ A => a h
    simp [M]; tauto
  rw [eq,split _ mb] at ca da
  rw [eq',split _ ma,crossing_comm G B A] at cb db
  change 4 ≤ crossing G M (S \ M) + degIn G M x at dm
  have rest : S \ M = A ∪ B := by ext; simp [M]; grind
  rw [rest,split _ ab,crossing_comm G M A,crossing_comm G M B] at dm
  omega

omit cap in
private theorem cut_pos {D : Finset V} (d : D ⊆ S) (pos : D.Nonempty) (rest : (S \ D).Nonempty)
    (bound : degIn G S x ≤ 5) : 2 ≤ crossing G D (S \ D) := by
  have l := cut_at_deleted crit out d pos
  have r := cut_at_deleted crit out sdiff_subset rest
  have eq : S \ (S \ D) = D := by ext; simp; grind
  rw [eq,crossing_comm] at r
  have p := degIn_union (G := G) (disjoint_sdiff (s := D) (t := S)) x
  rw [union_sdiff_of_subset d] at p
  omega

theorem unique_two_cut (a : A ⊆ S) (b : B ⊆ S)
    (left : A.Nonempty) (right : B.Nonempty)
    (l : (S \ A).Nonempty) (r : (S \ B).Nonempty)
    (ca : crossing G A (S \ A) ≤ 2) (cb : crossing G B (S \ B) ≤ 2) :
    A = B ∨ A = S \ B := by
  have nested {D E : Finset V} (d : D ⊆ S) (e : E ⊆ S) (k : D.Nonempty)
      (q : (S \ E).Nonempty) (sd : D ⊆ E)
      (cd : crossing G D (S \ D) ≤ 2) (ce : crossing G E (S \ E) ≤ 2) : D = E := by
    have eq : S \ (S \ E) = E := by ext; simp; grind
    have cov := two_ends crit out cap d sdiff_subset (disjoint_sdiff.mono_left sd)
      k q cd (by rw [eq,crossing_comm]; exact ce)
    ext; grind
  by_cases h : A ⊆ B
  · exact .inl (nested a b left r h ca cb)
  by_cases g : B ⊆ A
  · exact .inl (nested b a right l g cb ca).symm
  have u := sdiff_nonempty.mpr h
  have v := sdiff_nonempty.mpr g
  have ds : Disjoint (A \ B) (B \ A) := disjoint_sdiff.mono_left sdiff_subset
  have sa : A \ B ⊆ S := sdiff_subset.trans a
  have sb : B \ A ⊆ S := sdiff_subset.trans b
  have c := difference_cuts (G := G) a b
  have m := cut_pos crit out sa u (v.mono (subset_sdiff.mpr ⟨sb,ds.symm⟩)) cap
  have n := cut_pos crit out sb v (u.mono (subset_sdiff.mpr ⟨sa,ds⟩)) cap
  have cov := two_ends crit out cap sa sb ds u v (by omega) (by omega)
  right
  ext; grind

#print axioms unique_two_cut
end ThreeEdges.Palette
