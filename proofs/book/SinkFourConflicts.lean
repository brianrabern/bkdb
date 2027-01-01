import SinkTwoControls

/-! # The cost of changing the common colour, even between positions -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.V3.Partition Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D Q C Y U H : Finset V} {v w x y z : V} {c d : V → ℕ}

def conflicts (G : SimpleGraph V) [DecidableRel G.Adj] (U H : Finset V) (c d : V → ℕ) : Finset V :=
  U.filter fun v => ∃ y ∈ H, G.Adj v y ∧ c v = d y

namespace RowFrame
variable {a : ℕ} (col : FourOn G (attached G D Q) c)
    (q : RowFrame G D Q H) (paint : FourOn G (H \ Q) d)
local notation "E" => ((H \ Q) \ attached G D Q)
include col q paint

/-- A changed terminal needs an actual clash in its own component. -/
theorem clash (xq : x ∈ Q) (j : z ∈ anchors G D x) (n : d z ≠ c z) :
    ∃ v ∈ conflicts G (attached G D Q) E c d, Reach G D z v := by
  obtain ⟨C,g,zc⟩ := component_exists G (mem_anchors.mp j).1
  obtain ⟨e,_,dx,off,bad⟩ := q.certificate g zc xq j paint
  have sub := Component.attached_sub g zc (mem_biUnion.mpr ⟨x,xq,j⟩)
  by_contra no
  apply bad
  refine ⟨c,fun v i => mem_sdiff.mpr ⟨mem_range.mpr (col.bound _ (sub i)),?_⟩,
    fun _ i _ l => col.valid _ (sub i) _ (sub l)⟩
  intro h
  obtain ⟨y,k,r⟩ := mem_image.mp h
  obtain ⟨t,edge⟩ := mem_anchors.mp k
  rcases mem_insert.mp t with rfl|l
  · have a : v ∈ anchors G C y := mem_anchors.mpr ⟨i,edge.symm⟩
    rw [q.single g zc xq j,mem_singleton] at a
    exact n (dx.symm.trans (r.trans (congrArg c a)))
  have walk := Reach.mono (g.conn _ zc _ i) g.sub
  exact no ⟨v,mem_filter.mpr ⟨mem_filter.mpr ⟨g.sub i,z,mem_biUnion.mpr ⟨x,xq,j⟩,walk⟩,
    y,l,edge,r.symm.trans (off y l)⟩,walk⟩

theorem four_conflicts (mono : ∀ z ∈ Q.biUnion (anchors G D), c z = a)
    (k : z ∈ Q.biUnion (anchors G D)) (ne : d z ≠ a) :
    4 ≤ (conflicts G (attached G D Q) E c d).card := by
  obtain ⟨x,l,r⟩ := mem_biUnion.mp k
  have pick (y) (h : y ∈ Q) : ∃ u ∈ anchors G D y,
      ∃ v ∈ conflicts G (attached G D Q) E c d, Reach G D u v := by
    obtain ⟨u,i,e⟩ := mem_image.mp ((q.pal d paint _ l _ h).le (mem_image_of_mem d r))
    exact ⟨u,i,q.clash col paint h i (by rw [e,mono _ (mem_biUnion.mpr ⟨y,h,i⟩)]; exact ne)⟩
  let _ : Nonempty V := ⟨z⟩
  choose! u hu v hv walk using pick
  rw [← q.size]
  apply card_le_card_of_injOn v (fun _ i => hv _ i)
  intro y i w j e
  have a := walk y i
  rw [show v y = v w from e] at a
  have same := q.sep _ (mem_biUnion.mpr ⟨y,i,hu y i⟩) _
    (mem_biUnion.mpr ⟨w,j,hu w j⟩) (a.trans (Reach.symm (walk w j) (mem_anchors.mp (hu w j)).1))
  exact by_contra fun n => Finset.disjoint_left.mp (q.dis i j n) (hu y i) (same ▸ hu w j)

end RowFrame
end ThreeEdges.Support.Policy
