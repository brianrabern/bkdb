import SinkSplitTests

/-! # Each of the four wings must interrupt a connecting path -/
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

private theorem leaves (walk : Reach G A x y) (ax : x ∈ A)
    (l : i ∈ M x) (r : i ∉ M y) :
    ∃ v ∈ A, ∃ w ∈ A, G.Adj v w ∧ i ∈ M v ∧ i ∉ M w := by
  by_contra n
  have along (z) (h : Reach G A x z) : i ∈ M z := by
    induction h with
    | refl => exact l
    | tail p e ih => exact by_contra fun m => n ⟨_,Reach.mem p ax,_,e.2,e.1,ih,m⟩
  exact r (along y walk)

variable (p : FourTests G D Q Y c K)
    (cap : ∀ v ∈ ((Y \ Q) \ attached G D Q), degIn G (Y \ Q) v ≤ 5)
include p cap

/-- Unless the path visits a vertex with all five neighbours in E,
it must pass through four distinct internal vertices. Each has all
of its neighbours outside E (in the row-deleted graph) in one wing. -/
theorem four_stops (hit : Q ⊆ M x ∪ M y) (sub : A ⊆ E)
    (ax : x ∈ A) (ay : y ∈ A) (lo : degIn G E x ≤ 3) (hi : degIn G E y ≤ 3)
    (walk : Reach G A x y) (bound : ∀ v ∈ A, degIn G E v ≤ 4) :
    ∃ f : V → V, Set.InjOn f ↑Q ∧ ∀ i ∈ Q, f i ∈ A ∧ f i ≠ x ∧ f i ≠ y ∧
      degIn G (Y \ Q) (f i) = 5 ∧ (anchors G U₀ (f i)).Nonempty ∧
      anchors G U₀ (f i) = anchors G (wing G D i) (f i) ∧
      Set.InjOn c ↑(anchors G U₀ (f i)) := by
  obtain ⟨a,b,dis,_⟩ := p.halves cap hit (sub ax) (sub ay) lo hi
  have step (i) (k : i ∈ Q) : ∃ v ∈ A, ∃ w ∈ A, G.Adj v w ∧ i ∈ M v ∧ i ∉ M w := by
    rcases mem_union.mp (hit k) with l|l
    · exact leaves walk ax l (disjoint_left.mp dis l)
    exact leaves (Reach.symm walk ax) ay l (disjoint_left.mp dis.symm l)
  have one (i) (k : i ∈ Q) : ∃ v ∈ A, v ≠ x ∧ v ≠ y ∧
      degIn G (Y \ Q) v = 5 ∧ (anchors G U₀ v).Nonempty ∧
      anchors G U₀ v = anchors G (wing G D i) v ∧ Set.InjOn c ↑(anchors G U₀ v) := by
    obtain ⟨v,h,w,l,e,t,n⟩ := step i k
    obtain ⟨full,g,s⟩ := p.stop t (sub l) e n (cap _ (sub h))
    have u : U₀ ⊆ Y \ Q := (filter_subset ..).trans p.frame.sub
    have z := degIn_union (G := G) (disjoint_sdiff (s := U₀) (t := Y \ Q)) v
    rw [union_sdiff_of_subset u] at z
    have := bound v h
    refine ⟨v,h,?_,?_,full,card_pos.mp (show 0 < degIn G U₀ v by omega),g,s⟩
    · rintro rfl
      exact n (((p.seats _ lo (cap _ (sub h))).2 a.ge).2.2 _ (sub l) e t)
    rintro rfl
    exact n (((p.seats _ hi (cap _ (sub h))).2 b.ge).2.2 _ (sub l) e t)
  let _ : Nonempty V := ⟨x⟩
  choose! f good using one
  refine ⟨f,?_,good⟩
  intro i k j l eq
  by_contra n
  obtain ⟨_,_,_,_,⟨v,t⟩,h,_⟩ := good i k
  have g := (good j l).2.2.2.2.2.1
  rw [← eq] at g
  exact disjoint_left.mp (p.frame.disjoint_wings k l n)
    (mem_anchors.mp (h.le t)).1 (mem_anchors.mp (g.le t)).1

end FourTests
end ThreeEdges.Support.Policy
