import AbsentContact

/-! # XIII §2. An absent candidate shares the missing index
-/
namespace BK9.V3.Partition.MovingSystem
open Finset SimpleGraph HighLabels BK9.V3.Histories
variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel J.Adj]
    (A : MovingSystem G) {s t : A.State} {i h : A.Node}
    {S : Finset V} {P : Finset (Finset V)} {x y z u a : V}


variable (occ : A.occurs s J S P) (us : u ∈ S) (off : Off s.val.state.right u)
    (ex : External G A.p A.D A.ref s.val u x)
    (ey : External G A.p A.D A.ref s.val u y) (xy : x ≠ y)
    (candidate : z ∈ A.pool i) (uz : G.Adj u z) (ui : u ∉ A.carrier i)
    (row : z ∈ s.val.rows i.val) (old : a ∈ A.ref.state.H) (ua : G.Adj u a)
    {I : Finset V} (change : Changing G A.p A.D s.val I) (miss : a ∈ s.val.rows I)
    (no : ¬Completes G (s.val.rows I) u)
include occ us off ex ey xy candidate uz ui row old ua change miss no

theorem missing_index : I = i.val := by
  have j := A.at_state s
  have uh := (mem_sdiff.mp (occ.1.sub us)).1
  have az : a ≠ z := fun eq => disjoint_left.mp (j.base.tied.stable A.min).primary.disj
    ((A.ref_four i).sub (A.pool_sub i candidate)) (eq ▸ old)
  have ab := (change.index A.min j.stage).sub miss
  have zb := (A.four s i).sub row
  have apart {b c} (bh : b ∈ A.H s) (cb : c ∈ s.val.state.B) : b ≠ c :=
    fun eq => disjoint_left.mp (j.stage.tied.stable A.min).primary.disj cb (eq ▸ bh)
  have ch := A.changing s i
  have fail : ¬ Completes G (s.val.rows i.val) u := fun h =>
    ui ((A.carrier_iff uh).mpr ⟨h,off⟩)
  have small : ¬ Large G u := by
    apply j.stage.four_external A.min uh
      (card_eq_four.mpr ⟨x,y,a,z,xy,apart ex.now ab,apart ex.now zb,
        apart ey.now ab,apart ey.now zb,az,rfl⟩).ge
    simp only [mem_insert,mem_singleton]
    rintro _ (rfl|rfl|rfl|rfl)
    · exact ⟨ex.edge,ex.node⟩
    · exact ⟨ey.edge,ey.node⟩
    · exact ⟨ua,I,change,actualRows_in .refl I miss,no⟩
    exact ⟨uz,i.val,ch,A.pool_actual candidate,fail⟩
  have pz := ch.partial_contact A.min j.stage row uz fail
  have pa := change.partial_contact A.min j.stage miss ua no
  have unc := occ.1.node_uncounted A.min j.stage us off pz pa az.symm row
  have first := (j.missing_test A.min occ.1 us small off old ua change miss no az pz).1
  have second := A.candidate_test unc candidate row uh off ui uz
  exact (j.all _ j.path).unique occ.1 us small off first second

end BK9.V3.Partition.MovingSystem
