import HistoriesPartner

/-! XIII §2. At the terminal display, the moving tip b and the fixed
row u complete a six with the opposite four. If u is nonlarge every
subsequent B four at this index still lies in that six. -/
namespace BK9.V3.Histories.Display
open Finset SimpleGraph Relation BK9.V3.Partition

variable {V : Type} [DecidableEq V] [Fintype V] {G M : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel M.Adj]
  {A : MovingSystem G} {s t : A.State} {W U : Finset V} {l b u y : V}
  {X Y : A.Node} (d : Display A t M W U l b X Y)
  (hu : u ∈ U) (hit : u ∈ movingCarrier G A.ref Y.val)
include d hu hit

theorem six : G.IsNClique 6 (insert u (insert b (t.val.rows Y.val))) := by
  have cb := entered_full A.min (A.at_state t) (A.ref_four Y) d.right
    (mem_sdiff.mp (d.witness.sub d.triangle.hy)).1
  apply ((A.four t Y).four.insert cb).insert
  intro z hz
  rcases mem_insert.mp hz with rfl|m
  · exact d.witness.edges (d.triangle.second _ hu).symm
  exact (d.membership hu t Y).mp hit _ m

theorem fits (small : ¬ Large G u) (mem : y ∈ actualRows G A.p A.D A.ref Y.val)
    (uy : G.Adj u y) : y ∈ insert b (t.val.rows Y.val) := by
  by_contra out
  have clique := A.joint.base.clique A.min (A.ref_four Y)
  have sub : insert b (t.val.rows Y.val) ⊆ actualRows G A.p A.D A.ref Y.val :=
    insert_subset (actualRows_in .refl _ d.right) (actualRows_in (A.at_state t).path _)
  have c : Completes G (insert u (insert b (t.val.rows Y.val))) y := by
    intro z hz
    rcases mem_insert.mp hz with rfl|m
    · exact uy.symm
    exact clique mem (sub m) (fun eq => out (eq.symm ▸ m))
  exact small ⟨_,(d.six hu hit).insert c,mem_insert_of_mem (mem_insert_self ..)⟩

theorem fits_ref (small : ¬ Large G u) :
    A.ref.rows Y.val ⊆ insert b (t.val.rows Y.val) := by
  have full := (mem_movingCarrier.mp hit).1.resolve_left fun h =>
    disjoint_right.mp (A.joint.base.tied.stable A.min).primary.disj (d.old hu)
      ((A.ref_four Y).sub h)
  exact fun _ h => d.fits hu hit small (actualRows_in .refl _ h) (full _ h)

theorem fits_at (small : ¬ Large G u) (s : A.State) :
    s.val.rows Y.val ⊆ insert b (t.val.rows Y.val) :=
  fun _ h => d.fits hu hit small (actualRows_in (A.at_state s).path _ h)
    ((d.membership hu s Y).mp hit _ h)

theorem counted (s : A.State) : CountedFour G s.val.state.B (s.val.rows Y.val) := by
  have j := A.at_state t
  have h := (j.stage.tied.stable A.min).primary.flip
  have full := (d.membership hu t Y).mp hit
  rw [d.swap.index] at full
  have w := d.witness.enlarge (show A.H t \ A.D ⊆ A.H t from sdiff_subset)
  have count := w.isolated h j.stage.tied.filled.flip A.min d.swap.tip.1 d.swap.tip.2.ge
    full (d.triangle.second _ hu).ne.symm
  have before : CountedFour G t.val.state.B (t.val.rows Y.val) := by
    rw [d.swap.index]; exact ⟨_,count,Subset.refl _⟩
  exact before.walk A.min (A.between t s)

theorem small_tip (small : ¬ Large G u) : ¬ Large G b := by
  intro large
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (t.val.rows Y.val).card by
    rw [(A.four t Y).four.card_eq]; decide)
  have cb := entered_full A.min (A.at_state t) (A.ref_four Y) d.right
    (mem_sdiff.mp (d.witness.sub d.triangle.hy)).1
  have big := large.five A.min ((A.four t Y).four.insert cb) (mem_insert_self ..)
    (mem_insert_of_mem ha)
  exact small (big.five A.min ((A.four t Y).four.insert ((d.membership hu t Y).mp hit))
    (mem_insert_of_mem ha) (mem_insert_self ..))

end BK9.V3.Histories.Display
