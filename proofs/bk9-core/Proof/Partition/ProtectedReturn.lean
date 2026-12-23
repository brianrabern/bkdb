import InactiveEndPlacement
import LabelTests

/-! # A353 v2 XV §5.3. Opposite completions at a protected tip
with an occupied candidate contact -/

namespace BK9.V3.Partition.MovingSystem
open Finset Slots Static HighLabels

variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj] {W R T : Finset V}
  {P : Finset (Finset V)} {p a b i z y : V}
  (A : MovingSystem G) {s t : A.State} {n : A.Node}

/-- In the shared-edge case the candidate is the unique other
completion. We need no further candidate on the same node. -/
theorem protected_choices (act : Protected G s.val.state.flip i p R)
    (lab : s.val.state.right i = some (R,z))
    (occ : a ∈ A.pool n ∩ A.H s) (pa : G.Adj p a)
    (comp : Completes G (anchors G s.val.state.B p) b) : b = p ∨ b = a := by
  have j := A.at_state s
  have g := j.stage.tied.stable A.min
  have recd := g.right.label _ _ _ lab
  cases act.classify A.min g.flip.toGood recd.record with
  | transfer v d vr => exact (g.flip.no_transfer A.min act d vr).elim
  | paired _ one => exact .inl (one.2 _ comp)
  | two _ d _ => exact .inl (d.unique_left A.min comp)
  | edge u d ur twin =>
    have e : EdgeTwin G s.val.state p z := ⟨i,R,u,lab,d,ur⟩
    have zb := (mem_anchors.mp e.hit).1
    obtain ⟨pool,own⟩ := mem_inter.mp occ
    have az : G.Adj a z := ((twin.2 a pa.ne.symm
      (fun h => disjoint_left.mp g.primary.disj zb (h ▸ own))).mp pa).symm
    have zv := A.joint.base.mobile_full A.min (A.ref_four n) (A.pool_sub n pool)
      ⟨s.val,j.path,own⟩ (e.stays A.min j.stage j.back) az
    have row := j.stage.occupant A.min (A.four s n) (actualRows_in j.back _ zv) zb
    have eq := g.primary.flip.opp_coincide A.min.degree_le act.high.mem
      (act.high.saves A.min g.primary.flip) (A.four s n).sub (A.four s n).four row twin.1
    have ac := ((A.carrier_iff own).mp (A.pool_carrier n pool)).1
    rw [eq] at ac
    have same := (d.exact_right A.min ac).resolve_left pa.ne.symm
    exact (d.exact_right A.min comp).imp_right (fun h => h.trans same.symm)

/-- If p and the occupied candidate are both on H at a later state,
the four opposite p is entirely on B again. -/
theorem protected_four (act : Protected G s.val.state.flip i p R)
    (lab : s.val.state.right i = some (R,z))
    (occ : a ∈ A.pool n ∩ A.H s) (pa : G.Adj p a) (atH : a ∈ A.H t) :
    anchors G s.val.state.B p ⊆ t.val.state.B := by
  obtain ⟨I,eq⟩ := s.val.index (anchors G s.val.state.B p)
  have g := (A.at_state s).stage.tied.stable A.min
  have f : FourIndex G s.val I := ⟨by rw [eq]; exact filter_subset ..,by
    rw [eq]; exact act.high.four A.min g.primary.flip⟩
  obtain ⟨ft,sub⟩ := f.walk A.min (A.between s t)
  have later := (A.at_state t).stage.tied.stable A.min
  have lab' : t.val.state.right i = some (R,z) := by rw [A.right,← A.right s]; exact lab
  have ph : p ∈ A.H t := (later.right.label _ _ _ lab').sub act.xr
  have lock : t.val.rows I ⊆ s.val.rows I := by
    intro b hb
    refine (sub (.inl hb)).resolve_right ?_
    intro full
    rw [eq] at full
    have out := disjoint_left.mp later.primary.disj (ft.sub hb)
    rcases A.protected_choices act lab occ pa full with rfl | rfl
    · exact out ph
    exact out atH
  rw [← eq,← eq_of_subset_of_card_le lock (by rw [ft.four.card_eq,f.four.card_eq])]
  exact ft.sub

end BK9.V3.Partition.MovingSystem
