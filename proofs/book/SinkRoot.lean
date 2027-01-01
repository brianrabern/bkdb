import SinkExterior
import BoundarySpare
import BoundaryBridge

/-! # Restoring just one edge at the row gives a failed list problem -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.V3.Partition Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D Q C Y U H : Finset V} {v w x y z : V} {c d : V → ℕ}
namespace RowFrame
open ThreeEdges.Boundary
variable (p : RowFrame G D Q Y) (g : Component G D C) (zc : z ∈ C)
    (xq : x ∈ Q) (j : z ∈ anchors G D x)
local notation "E" => ((Y \ Q) \ attached G D Q)
include p g zc xq j

theorem single : anchors G C x = {z} := by
  ext w
  rw [mem_anchors,mem_singleton]
  constructor
  · intro h
    exact p.sep z (mem_biUnion.mpr ⟨x,xq,j⟩) w
      (mem_biUnion.mpr ⟨x,xq,mem_anchors.mpr ⟨g.sub h.1,h.2⟩⟩)
      (Reach.mono (g.conn _ zc _ h.1) g.sub)
  rintro rfl
  exact ⟨zc,(mem_anchors.mp j).2⟩

omit g zc j xq in
theorem outside (xq' : x ∈ Q) (col : FourOn G (Y \ Q) c) (h : c x < 4) :
    FourOn G (insert x E) c := by
  have no (v) (l : v ∈ E) (e : G.Adj x v) : False :=
    (mem_sdiff.mp l).2 (in_attached (mem_biUnion.mpr ⟨x,xq',
      (p.ext x xq').le (mem_anchors.mpr ⟨(mem_sdiff.mp l).1,e⟩)⟩))
  constructor
  · intro v k
    rcases mem_insert.mp k with rfl|l
    · exact h
    exact col.bound _ (mem_sdiff.mp l).1
  intro v k w l e
  rcases mem_insert.mp k with rfl|a
  · rcases mem_insert.mp l with rfl|b
    · exact (e.ne rfl).elim
    exact (no _ b e).elim
  rcases mem_insert.mp l with rfl|b
  · exact (no _ a e.symm).elim
  exact col.valid _ (mem_sdiff.mp a).1 _ (mem_sdiff.mp b).1 e

theorem small : Disjoint (insert x E) C ∧ insert x E ∪ C ⊆ Y ∧ Piece G (insert x E) C := by
  have ct := Component.attached_sub g zc (mem_biUnion.mpr ⟨x,xq,j⟩)
  have dis : Disjoint (insert x E) C := by
    apply Finset.disjoint_left.mpr
    intro v h k
    rcases mem_insert.mp h with rfl|l
    · exact (mem_sdiff.mp (p.sub (g.sub k))).2 xq
    exact (mem_sdiff.mp l).2 (ct k)
  have sub : insert x E ∪ C ⊆ Y := union_subset
    (insert_subset (p.row xq) (sdiff_subset.trans sdiff_subset))
    (g.sub.trans (p.sub.trans sdiff_subset))
  refine ⟨dis,sub,g.nonempty,g.conn,fun v k => ?_⟩
  have l := (degIn_mono (G := G) sub v).trans (p.low _ (g.sub k))
  rw [degIn_union dis,add_comm] at l
  exact l.trans (card_range _).ge

/-- Give x the colour of its contact. The resulting lists on this
component cannot be coloured, even with the other seven removed. -/
theorem fails (col : FourOn G (Y \ Q) c) (eq : c x = c z) :
    ¬ ListCol G C (palette G (insert x E) c) := by
  rintro ⟨f,h,t⟩
  have k : z ∈ Q.biUnion (anchors G D) := mem_biUnion.mpr ⟨x,xq,j⟩
  have zf : f z ≠ c z := fun e => (mem_sdiff.mp (h _ zc)).2
    (mem_image.mpr ⟨x,mem_anchors.mpr ⟨mem_insert_self ..,(mem_anchors.mp j).2.symm⟩,eq.trans e.symm⟩)
  let d := fun v => if v ∈ C then f v else c v
  have cross (u) (i : u ∈ C) (v) (a : v ∈ Y \ Q) (n : v ∉ C) (e : G.Adj u v) : d u ≠ d v := by
    have b : v ∈ E := mem_sdiff.mpr ⟨a,fun o => n (g.closed _ i _ (mem_filter.mp o).1 e)⟩
    rw [show d v = c v from ite_eq_right n,show d u = f u from ite_eq_left i]
    exact fun r => (mem_sdiff.mp (h _ i)).2
      (mem_image.mpr ⟨v,mem_anchors.mpr ⟨mem_insert_of_mem b,e⟩,r.symm⟩)
  have paint : FourOn G (Y \ Q) d := by
    constructor
    · intro v a
      by_cases i : v ∈ C
      · simpa [d,i] using mem_range.mp (mem_sdiff.mp (h _ i)).1
      simpa [d,i] using col.bound _ a
    intro v a w b e
    by_cases i : v ∈ C
    · by_cases o : w ∈ C
      · simpa [d,i,o] using t v i w o e
      exact cross v i w b o e
    by_cases o : w ∈ C
    · exact (cross w o v a i e.symm).symm
    simpa [d,i,o] using col.valid _ a _ b e
  apply zf
  rw [← show d z = f z from ite_eq_left zc]
  exact p.rigid paint col k fun w a n => ite_eq_right fun i =>
    n (p.sep z k w a (Reach.mono (g.conn _ zc _ i) g.sub))

end RowFrame
end ThreeEdges.Support.Policy
