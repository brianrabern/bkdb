import MissingCandidate

/-! # XIII §2. From two external H contacts and an absent candidate
to a missing contact with a prescribed index. -/
namespace BK9.V3.Partition.MovingSystem
open Finset SimpleGraph HighLabels BK9.V3.Histories
variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel J.Adj]
    (A : MovingSystem G) {s t : A.State} {i h : A.Node}
    {S : Finset V} {P : Finset (Finset V)} {x y z u a : V}

omit [DecidableRel J.Adj] in
theorem pool_actual {s : A.State} (xz : x ∈ A.pool i) :
    x ∈ actualRows G A.p A.D s.val i.val :=
  actualRows_in (A.at_state s).back i.val (A.pool_sub i xz)

omit [DecidableRel J.Adj] in
theorem candidate_external (uh : u ∈ A.H s) (off : Off s.val.state.right u)
    (xz : x ∈ A.pool i) (xh : x ∈ A.H s) (edge : G.Adj u x) (out : u ∉ A.carrier i) :
    External G A.p A.D A.ref s.val u x :=
  ⟨(A.ref_four i).sub (A.pool_sub i xz),xh,edge,i.val,A.changing s i,A.pool_actual xz,
    fun h => out ((A.carrier_iff uh).mpr ⟨h,off⟩)⟩

variable (occ : A.occurs s J S P) (us : u ∈ S) (off : Off s.val.state.right u)
    (ex : External G A.p A.D A.ref s.val u x)
    (ey : External G A.p A.D A.ref s.val u y) (xy : x ≠ y)
    (candidate : z ∈ A.pool i) (uz : G.Adj u z) (ui : u ∉ A.carrier i)
include occ us off ex ey xy candidate uz ui

theorem absent_candidate (xz : x ≠ z) (yz : y ≠ z) :
    z ∈ s.val.rows i.val ∧ ∃ a, Missing G A.p A.D A.ref s.val u a := by
  have j := A.at_state s
  have uh := (mem_sdiff.mp (occ.1.sub us)).1
  have zb : z ∈ s.val.state.B := by
    apply (j.stage.tied.filled z).resolve_right
    intro zh
    apply j.three_external A.min occ.1 us (card_eq_three.mpr ⟨x,y,z,xy,xz,yz,rfl⟩)
    · intro a ha
      simp only [mem_insert,mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · exact ex
      · exact ey
      exact A.candidate_external uh off candidate zh uz ui
    exact fun _ _ _ label mem => (off _ _ _ label mem).elim
  have row := j.stage.occupant A.min (A.four s i) (A.pool_actual candidate) zb
  have partial' := (A.changing s i).partial_contact A.min j.stage row uz
    (fun h => ui ((A.carrier_iff uh).mpr ⟨h,off⟩))
  have four := partial_four A.min (j.stage.tied.stable A.min).primary.flip
    (occ.1.enlarge sdiff_subset) us partial'
  obtain ⟨_,_,_,_,Y,le,all⟩ := joint_count A.min j occ.1 us
    (show ({x,y} : Finset V).Nonempty from ⟨x,mem_insert_self ..⟩) (by
      intro a ha
      rcases mem_insert.mp ha with rfl | h
      · exact ex
      exact (mem_singleton.mp h).symm ▸ ey)
  rw [card_pair xy] at le
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < Y.card by omega)
  exact ⟨row,a,all a ha⟩

end BK9.V3.Partition.MovingSystem
