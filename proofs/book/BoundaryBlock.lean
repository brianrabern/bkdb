import BoundaryOdd

/-! # The obstruction in a single block is literal equality of rows -/
namespace ThreeEdges.Boundary
open Function Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest ThreeEdges.Fours ThreeEdges.Bits
open scoped Classical
variable {V T : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D H S L : Finset V} {x y : V} {w : V → ℤ} {a : ℕ} {c : V → Colour}

open ThreeEdges.Cut

def contrast (i j v : V) : ℤ := (if v = i then 1 else 0) - (if v = j then 1 else 0)

omit [DecidableRel G.Adj] in
theorem test_block {i j : V} (b : TwoConnOn G D) (u : i ∈ D) (v : j ∈ D) :
    Balanced G (contrast i j) D :=
  .block ⟨i,u⟩ b (by simp [contrast,sum_sub_distrib,u,v])

theorem test_value {i j : V} (u : i ∈ D) (v : j ∈ D) (x : V) :
    weight G D (contrast i j) x =
      (if G.Adj i x then 1 else 0) - (if G.Adj j x then 1 else 0) := by
  unfold weight
  rw [← sum_filter]
  simp [contrast,sum_sub_distrib,u,v]

/-- The two weights are indistinguishable precisely when the two
nonempty neighbourhoods coincide. -/
theorem equal_rows (b : TwoConnOn G D) (h : x ∈ ports G H D) (k : y ∈ ports G H D)
    (same : ∀ w, Balanced G w D → weight G D w x = weight G D w y) :
    anchors G D x = anchors G D y := by
  have inc {a d : V} (m : d ∈ ports G H D)
      (eq : ∀ w, Balanced G w D → weight G D w a = weight G D w d) :
      anchors G D a ⊆ anchors G D d := by
    intro i p
    obtain ⟨u,e⟩ := mem_anchors.mp p
    obtain ⟨j,v,f⟩ := degIn_pos_iff.mp (mem_filter.mp m).2
    refine mem_anchors.mpr ⟨u,?_⟩
    have r := eq _ (test_block b u v)
    rw [test_value u v,test_value u v,ite_eq_left e.symm,ite_eq_left f.symm] at r
    by_contra n
    rw [ite_eq_right (fun l => n l.symm : ¬G.Adj i d)] at r
    split at r <;> omega
  exact Subset.antisymm (inc k same) (inc h (fun w a => (same w a).symm))

variable [Fintype V]
local notation "Hi" => hi G S
local notation "Lo" => lo G S

theorem block_collision (m : Core G S) (big : 3 ≤ (Hi).card)
    (tri : ∀ v ∈ Hi, degIn G Hi v = 2)
    (blocks : ∀ U, Component G Lo U → TwoConnOn G U) :
    ∃ U, Component G Lo U ∧ (signals G Hi U).card ≤ 3 ∧
      ∃ x ∈ ports G Hi U,
        (1 < U.card ∧ anchors G U x = U) ∨
        ∃ y ∈ ports G Hi U, G.Adj x y ∧ anchors G U x = anchors G U y := by
  obtain ⟨U,d,l,x,h,_,a⟩ := collision m big tri
  refine ⟨U,d,l,x,h,?_⟩
  rcases a with a|⟨y,k,e,s⟩
  · left
    obtain ⟨i,u,f⟩ := degIn_pos_iff.mp (mem_filter.mp h).2
    have eq : anchors G U x = U := by
      apply Subset.antisymm (filter_subset ..)
      intro j v
      have r := a _ (test_block (blocks _ d) u v)
      rw [test_value u v,ite_eq_left f.symm] at r
      refine mem_anchors.mpr ⟨v,?_⟩
      split at r
      · exact (show G.Adj j x by assumption).symm
      omega
    refine ⟨?_,eq⟩
    by_contra! n
    have t := eq_of_subset_of_card_le (singleton_subset_iff.mpr u)
      (by rw [card_singleton];exact n)
    have r := a (fun _ => 1) (by rw [← t]; exact .point _)
    unfold weight at r
    rw [← t,sum_singleton,ite_eq_left f.symm] at r
    exact one_ne_zero r
  exact .inr ⟨y,k,e,equal_rows (blocks _ d) h k s⟩

#print axioms block_collision
end ThreeEdges.Boundary
