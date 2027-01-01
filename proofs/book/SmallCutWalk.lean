import SmallCutTrace

/-! # A closed walk preserves the whole collection of zero- and one-edge cuts -/
namespace ThreeEdges.SmallCuts
open Finset SimpleGraph BK9 BK9.V3 Relation
variable {V : Type} [DecidableEq V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj] {S A B T W : Finset V} {x y : V} {k n : ℕ}

/-- A sufficient local hypothesis for deleting x without changing
any cut up to the threshold. -/
def Together (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V) (k : ℕ) :=
  ∀ A ⊆ S, crossing G A (S \ A) ≤ k →
    min (degIn G A x) (degIn G (S \ A) x) = 0

theorem critical (h : CriticalOn J W) (le : J ≤ G) (hx : x ∈ W)
    (cap : degIn J W x ≤ 5) (inside : W.erase x ⊆ S)
    (sat : anchors G S x ⊆ W.erase x) : Together G S x 1 := by
  intro A sub few
  by_contra n
  have pos {B : Finset V} (inc : B ⊆ S) (b : 0 < degIn G B x) :
      (W.erase x ∩ B).Nonempty := by
    obtain ⟨v,l⟩ := card_pos.mp b
    exact ⟨v,mem_inter.mpr ⟨sat (filter_subset_filter _ inc l),(mem_anchors.mp l).1⟩⟩
  have eq : W.erase x = (W.erase x ∩ A) ∪ (W.erase x ∩ (S \ A)) := by
    ext v
    have t : v ∈ W.erase x → v ∈ S := fun k => inside k
    simp only [mem_union,mem_inter,mem_sdiff]
    tauto
  have two := h.erase_cut hx cap eq (disjoint_sdiff.mono inter_subset_right inter_subset_right)
    (pos sub (by omega)) (pos sdiff_subset (by omega))
  have inc : cutEdges J (W.erase x ∩ A) (W.erase x ∩ (S \ A)) ⊆ cutEdges G A (S \ A) := by
    intro e l
    obtain ⟨i,j,a⟩ := mem_cutEdges.mp l
    exact mem_cutEdges.mpr ⟨(mem_inter.mp i).2,(mem_inter.mp j).2,le a⟩
  rw [← card_cutEdges] at two few
  exact (show ¬ (2 : ℕ) ≤ 1 by decide) ((two.trans (card_le_card inc)).trans few)

theorem unchanged (out : x ∉ S) (old : Together G S x n) (one : k ≤ n) :
    trace G S x k = shores G S k := by
  apply Subset.antisymm (restrict out)
  intro A h
  obtain ⟨sub,n⟩ := mem.mp h
  exact (options out).mpr ⟨sub,by rw [old A sub (n.trans one),add_zero]; exact n⟩

def Step (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ) (X Y : Finset V) :=
  ∃ S x y, X = insert x S ∧ Y = insert y S ∧ x ∉ S ∧ y ∉ S ∧
    2*n < degIn G S x ∧ 2*n < degIn G S y ∧ Together G S x n

theorem monotone (path : ReflTransGen (Step G n) S T) (one : k ≤ n) :
    (shores G T k).card ≤ (shores G S k).card := by
  induction path with
  | refl => exact le_rfl
  | tail _ e ih =>
    apply le_trans _ ih
    obtain ⟨A,u,v,rfl,rfl,a,b,g,f,t⟩ := e
    rw [← count a (by omega : 2*k < degIn G A u),unchanged a t one,
      ← count b (by omega : 2*k < degIn G A v)]
    exact card_le_card (restrict b)

/-- No connectedness assumption on the incoming neighbourhood. -/
theorem recurrent (a : x ∉ S) (b : y ∉ S) (g : 2*n < degIn G S x)
    (f : 2*n < degIn G S y) (old : Together G S x n)
    (back : ReflTransGen (Step G n) (insert y S) (insert x S)) :
    Together G S y n := by
  intro A sub few
  let j := crossing G A (S \ A)
  have le := monotone back few
  rw [← count a (by omega : 2*j < degIn G S x),unchanged a old few,
      ← count b (by omega : 2*j < degIn G S y)] at le
  have eq := eq_of_subset_of_card_le (restrict b) le
  have h := ((options b).mp (eq.ge (mem.mpr ⟨sub,le_rfl⟩))).2
  omega

end ThreeEdges.SmallCuts
