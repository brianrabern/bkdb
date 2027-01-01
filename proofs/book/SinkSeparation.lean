import SinkRowPalette

/-! # Eight contacts require eight separate low components -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.V3.Partition Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D H Q A U : Finset V} {x y z w i : V} {c : V → ℕ} {a : ℕ}

omit [DecidableRel G.Adj] in
/-- A colouring change on at most two contacts leaves some pair
untouched. If the four palettes coincide, none can change. -/
theorem unchanged_pair {N : V → Finset V} {d : V → ℕ}
    (size : Q.card = 4) (sep : (Q : Set V).PairwiseDisjoint N)
    (pal : ∀ u ∈ Q, ∀ v ∈ Q, (N u).image d = (N v).image d)
    (hz : z ∈ Q.biUnion N) (hw : w ∈ Q.biUnion N)
    (same : ∀ v ∈ Q.biUnion N, v ≠ z → v ≠ w → d v = a) : d z = a := by
  obtain ⟨u,k,l⟩ := mem_biUnion.mp hz
  obtain ⟨v,g,h⟩ := mem_biUnion.mp hw
  obtain ⟨j,r,m⟩ := exists_mem_notMem_of_card_lt_card
    (show ({u,v} : Finset V).card < Q.card by
      have := card_insert_le u ({v} : Finset V); rw [card_singleton] at this; omega)
  simp only [mem_insert,mem_singleton,not_or] at m
  obtain ⟨t,b,e⟩ := mem_image.mp ((pal u k j r).le (mem_image_of_mem d l))
  exact e.symm.trans (same t (mem_biUnion.mpr ⟨j,r,b⟩)
    (fun eq => Finset.disjoint_left.mp (sep r k m.1) b (eq.symm ▸ l))
    (fun eq => Finset.disjoint_left.mp (sep r g m.2) b (eq.symm ▸ h)))

variable [Fintype V] {P : Policy V} {r s : Sides V} {b : Bool} {K : Holds V}
    (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (cur : (P.chosen G r).current K s)
    (df : D ⊆ fixed G s b) (stop : Stuck G s b D)
    (row : Row G (s b) Q i) (iq : i ∈ Q) (four : Q.card = 4)
    (pairs : ∀ u ∈ Q, (anchors G D u).card = 2)
    (col : FourOn G (slice G s b D \ Q) c)
    (mono : ∀ u ∈ Q, ∀ v ∈ anchors G D u, c v = a)
include m sel cur df stop row iq four pairs col mono

/-- Even allowing paths through other releases of degree at most four
in the reduced side, no two of the eight contacts can be joined. -/
theorem Stuck.separate (sub : U ⊆ slice G s b D \ Q)
    (low : ∀ v ∈ U, degIn G (slice G s b D) v ≤ 4) :
    let A := Q.biUnion (anchors G D)
    A.card = 8 ∧ ∀ z ∈ A, z ∈ U → ∀ w ∈ A, Reach G U z w → w = z := by
  intro A
  have sep : (Q : Set V).PairwiseDisjoint (anchors G D) :=
    fun _ k _ l n => row.separate_four m sel cur df iq four k l n
  refine ⟨?_,?_⟩
  · unfold A
    rw [card_biUnion sep,sum_congr rfl pairs]
    simp [four]
  intro z za zu w wa path
  by_contra ne
  let H := slice G s b D \ Q
  have extra (v) (k : v ∈ U) (h : v ∈ A) : degIn G H v < 4 := by
    obtain ⟨u,l,g⟩ := mem_biUnion.mp h
    have hs : H ⊆ (slice G s b D).erase u := fun t j =>
      mem_erase.mpr ⟨fun e => (mem_sdiff.mp j).2 (e.symm ▸ l),(mem_sdiff.mp j).1⟩
    have us : u ∈ slice G s b D := mem_union_left _ (row.in_releases l)
    exact lt_of_le_of_lt (degIn_mono hs v)
      (lt_of_lt_of_le (degIn_erase_lt us (mem_anchors.mp g).2.symm) (low _ k))
  have same (v) (k : v ∈ A) : c v = a := by
    obtain ⟨u,l,h⟩ := mem_biUnion.mp k
    exact mono _ l _ h
  obtain ⟨y,l,d,p,n,rest⟩ := contact_change path sub zu za wa ne
    (fun v k => (degIn_mono sdiff_subset v).trans (low v k)) extra col same
  exact n (unchanged_pair four sep (fun _ k _ j =>
    stop.palette m sel cur row iq four df pairs p k j) za l rest)

#print axioms Stuck.separate
end ThreeEdges.Support.Policy
