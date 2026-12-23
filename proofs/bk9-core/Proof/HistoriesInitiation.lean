import HistoriesPlace

/-! XIII §2 and XV §6. Initiate at the fixed row. If the current Y
candidate is b, use both links to the terminal triangle. Otherwise the
selected entrant sees one of these links, or sees b itself in the witness.
All cyclicity used by the additional test is on the reduced side. -/
namespace BK9.V3.Histories.Display
open Finset SimpleGraph Relation BK9.V3.Partition

variable {V : Type} [DecidableEq V] [Fintype V] {G M J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel M.Adj] [DecidableRel J.Adj]
  {A : MovingSystem G} {s t : A.State} {W U S : Finset V} {l b u w : V}
  {X Y : A.Node} (d : Display A t M W U l b X Y) (hu : u ∈ U)
  (witness : Witness G (A.H s \ A.D) J S) (low : u ∈ lowPart J 4 S)
  (hit : u ∈ movingCarrier G A.ref Y.val)
  (row : w ∈ A.ref.rows Y.val) (now : w ∈ A.H s)
  (gain : cost G (A.H s) = cost G ((A.H s).erase u) + 5)
  (star : anchors G (A.H s) u = insert w (anchors J S u))
  (mates : U.erase u ⊆ anchors J S u)
include d hu mates

theorem links : 2 ≤ degIn G (S.erase u) b := by
  have sub : U.erase u ⊆ anchors G (S.erase u) b := by
    intro z hz
    exact mem_anchors.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hz).1,(mem_anchors.mp (mates hz)).1⟩,
      d.witness.edges (d.triangle.second _ (mem_erase.mp hz).2)⟩
  have n := card_le_card sub
  rw [card_erase_of_mem hu,d.triangle.size] at n
  exact n

include witness low hit row now gain star

theorem initiation : False := by
  have j := A.at_state s
  obtain ⟨us,four⟩ := mem_filter.mp low
  have key := gain_index A.min j (A.ref_four Y) (mem_sdiff.mp (witness.sub us)).1 gain
    ((d.membership hu s Y).mp hit)
  have fw : Completes G (anchors G s.val.state.B u) w :=
    key ▸ entered_full A.min j (A.ref_four Y) row now
  have old := (A.ref_four Y).sub row
  have hw : w ∈ A.H s \ A.D := mem_sdiff.mpr ⟨now,reference_clean A.min j old⟩
  have clean : anchors G (A.H s) u ⊆ A.H s \ A.D := by
    rw [star]
    exact insert_subset hw ((filter_subset _ _).trans witness.sub)
  have edge : G.Adj u w := (mem_anchors.mp
    (show w ∈ anchors G (A.H s) u by rw [star]; exact mem_insert_self ..)).2
  have cyc := new_reduced A.min j (witness.sub us) old now edge
  obtain ⟨y,yr,yb,place,pick⟩ := d.place hu hit gain
  have test : Additional G J s.val.state A.D S u y := by
    by_cases eq : w = b
    · subst w
      exact .second b four star fw (d.links hu mates)
    apply Additional.third w four star fw cyc
    by_cases here : b ∈ A.H s
    · have ub : b ∈ anchors G (A.H s) u :=
        mem_anchors.mpr ⟨here,d.witness.edges (d.triangle.second _ hu).symm⟩
      rw [star] at ub
      have bs := (mem_anchors.mp ((mem_insert.mp ub).resolve_left (Ne.symm eq))).1
      have ne : y ≠ b := fun h =>
        disjoint_left.mp (j.stage.tied.stable A.min).primary.disj (mem_anchors.mp yb).1 (h.symm ▸ here)
      have yb' := (A.ref_four Y).four.isClique yr d.right ne
      exact card_pos.mpr ⟨b,mem_anchors.mpr
        ⟨mem_erase.mpr ⟨(d.triangle.second _ hu).ne,bs⟩,yb'⟩⟩
    rw [pick here]
    exact le_trans (by decide : 1 ≤ 2) (d.links hu mates)
  have act := j.initiate witness us (.additional gain clean place yb test)
  exact disjoint_left.mp (A.joint.base.tied.stable A.min).primary.disj
    (j.specified A.min act ((A.ref_four Y).sub yr)) (d.old hu)

end BK9.V3.Histories.Display
