import InactivePools
import Partition.ThreeExternal

/-! # XIII §2. Comparing an absent candidate and a lost reference contact -/
namespace BK9.V3.Partition.MovingSystem
open Finset SimpleGraph HighLabels BK9.V3.Histories
variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel J.Adj]
    (A : MovingSystem G) {s t : A.State} {i h : A.Node}
    {S : Finset V} {P : Finset (Finset V)} {x y z u a : V}

omit [DecidableRel J.Adj] in
theorem uncounted_option (unc : ¬ CountedFour G s.val.state.B (s.val.rows i.val))
    (candidate : z ∈ A.pool i) :
    OptionAt G A.p s.val.state z ∧
      ∃ t : A.State, ∃ b, OrdinaryUse G A.D t.val i.val b := by
  obtain ⟨t,I,d,W,b,w,mv,eq⟩ := A.use_at i
  have j := A.at_state t
  obtain ⟨hi,off⟩ := off_high_iff.mp (mem_movingHighs.mp mv)
  have high : High G (A.H t \ A.D) b := ⟨I,W,w,hi.1,d,hi.2.ge⟩
  have full : High G (A.H t) b := ⟨I,W,w.enlarge sdiff_subset,hi.1,d,hi.2.ge⟩
  have small : ¬ Large G b := by
    intro big
    have h := (j.stage.tied.stable A.min).primary.flip
    have count : CountedFour G t.val.state.B (t.val.rows i.val) := by
      rw [eq]
      exact ⟨_,h.large_isolated A.min full.mem big (full.saves A.min h),Subset.refl _⟩
    exact unc (count.walk A.min (A.between t s))
  refine ⟨?_,t,b,eq,high,small,off⟩
  unfold pool at candidate
  rw [(j.pool_at A.min w mv eq).2 small] at candidate
  have opt := (mem_inter.mp candidate).2
  rw [j.stage.tied.toChosen.options_eq (transit_restricted A.min (A.between t s))] at opt
  exact mem_options.mp opt

omit [DecidableRel J.Adj] in
theorem candidate_test (unc : ¬ CountedFour G s.val.state.B (s.val.rows i.val))
    (candidate : z ∈ A.pool i) (hit : z ∈ s.val.rows i.val) (uh : u ∈ A.H s)
    (off : Off s.val.state.right u) (ui : u ∉ A.carrier i) (edge : G.Adj u z) :
    Test G A.p A.D s.val i.val u := by
  obtain ⟨opt,t,b,a⟩ := A.uncounted_option unc candidate
  exact ordinary_test A.min (A.at_state s).stage (A.between s t) a unc uh off
    (fun h => ui ((A.carrier_iff uh).mpr ⟨h,off⟩)) ⟨z,hit,opt,edge⟩

end BK9.V3.Partition.MovingSystem
