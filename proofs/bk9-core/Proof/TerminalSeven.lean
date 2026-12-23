import JointTerminal
import WitnessEight
import DifferentTriangle

/-! # XIII §1. At an actual joint maximum, a terminal high on a seven
belongs to a complete class with precisely three H members. -/
namespace BK9.V3.Slots.MovingTerminal
open Finset SimpleGraph HighLabels BK9.V3.Partition Displays.WitnessPlacement
variable {A N : Type*} {V : Type} [DecidableEq V] [Fintype V]
    {F : Restriction A N V} {G J : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel J.Adj]
    {s : A} {S T R : Finset V} {P : Finset (Finset V)}
    {x y u : V} {X Y : N} {M : MovingFamily G F}
    (d : MovingTerminal M s J S P T x y X Y)
    (q : JointFamily M) (m : Reverse.Minimum G)
include d q m

theorem large_class (big : Large G x) :
    ∃ E, CompleteClass G E ∧ E.card = 7 ∧ x ∈ E ∧ (E ∩ F.H s).card ≤ 3 := by
  have t := (q.joint s).stage.tied
  have h := (t.stable m).primary.flip
  have hi := (M.tips d.occurs d.triangle).1
  have i := M.inputs d.occurs
  have a : High G (q.state s).state.H x := ⟨J,S,q.full d.occurs,hi.1,_,hi.2.ge⟩
  obtain ⟨E,c,xe⟩ := a.complete m t big
  have seven := c.full.resolve_right
    ((q.full d.occurs).no_high_eight m h t.filled.flip i.labels i.ore hi xe)
  refine ⟨E,c,seven.card_eq,xe,?_⟩
  have eq := c.opposite m t xe a.mem (a.saves m h)
  have four := (a.four m h).card_eq
  rw [eq] at four
  have dis : Disjoint (E ∩ (q.state s).state.H) (E ∩ (q.state s).state.B) :=
    h.disj.mono inter_subset_right inter_subset_right
  have le := card_le_card (union_subset inter_subset_left inter_subset_left :
    E ∩ (q.state s).state.H ∪ E ∩ (q.state s).state.B ⊆ E)
  rw [card_union_of_disjoint dis,four,seven.card_eq] at le
  rw [q.side]
  omega

theorem no_seven_gain (ut : u ∈ T) (xr : x ∈ R) (ur : u ∈ R) (cl : G.IsNClique 7 R)
    (gain : GainFive G (F.H s) u) (inside : anchors G (F.H s) u ⊆ S) : False := by
  obtain ⟨E,c,size,xe,_⟩ := d.large_class q m ⟨R,cl,xr⟩
  exact d.no_initiation q m ut c size (seven_inside m c.piece cl xr xe ur) gain inside

theorem small_five (xr : x ∈ R) (cl : G.IsNClique 5 R)
    (four : 4 ≤ (R ∩ F.H s).card) : ¬ Large G x := by
  intro big
  obtain ⟨E,c,_,xe,le⟩ := d.large_class q m big
  have sub := large_five_inside m c.piece big cl xr xe
  have := (card_le_card (inter_subset_inter_right sub)).trans le
  omega

end BK9.V3.Slots.MovingTerminal
