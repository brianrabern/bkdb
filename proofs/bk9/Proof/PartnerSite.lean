import TriangleIdentity

/-! # XIII §1. With a common triangle the partners do not lie on one site -/
namespace BK9.V3.Slots.MovingTerminal
open Finset SimpleGraph HighLabels BK9.V3.Partition
variable {A N : Type*} {V : Type} [DecidableEq V] [Fintype V]
    {F : Restriction A N V} {G J I : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel J.Adj] [DecidableRel I.Adj]
    {s t : A} {S T W : Finset V} {P Q : Finset (Finset V)}
    {x y z : V} {X Y Z : N} {M : MovingFamily G F}
    (d : MovingTerminal M s J S P T x y X Y)
    (e : MovingTerminal M t I W Q T x z X Z)
    (q : JointFamily M) (m : Reverse.Minimum G)
    (yz : y ≠ z)
include d

omit [DecidableRel I.Adj] in
theorem wing_four : G.IsNClique 4 (insert y T) := by
  have tri : G.IsNClique 3 T :=
    ⟨fun _ h _ k ne => (M.inputs d.occurs).witness.edges (d.triangle.clique _ h _ k ne),
      d.triangle.size⟩
  exact tri.insert fun _ h => (d.swap.adjacent h).symm

include e q m yz

theorem partner_edge : ¬ G.Adj y z := by
  intro edge
  have t := (q.joint s).stage.tied
  have four := d.wing_four
  have sub : insert y T ⊆ F.H s :=
    insert_subset (mem_inter.mp d.swap.occupied).2 (fun _ h => d.fixed h s)
  have hit : Completes G (insert y T) z := by
    intro v hv
    rcases mem_insert.mp hv with rfl | h
    · exact edge.symm
    exact (e.swap.adjacent h).symm
  have five := four.insert hit
  have yin : y ∈ insert z (insert y T) := mem_insert_of_mem (mem_insert_self ..)
  have small := d.swap.small_five q m yin five
    (four.card_eq.ge.trans (card_le_card (subset_inter (subset_insert z _) sub)))
  have zsmall : ¬ Large G z := fun big => small (big.five m five (mem_insert_self ..) yin)
  have r : Recorded G (q.state s).state.H (insert y T) z :=
    ⟨by rw [← q.side]; exact sub,four,hit,zsmall⟩
  have xout : x ∉ insert y T := fun h => (mem_insert.mp h).elim d.triangle.ne d.triangle.x_out
  have row := mem_sdiff.mpr (show x ∈ (q.state s).state.H ∧ x ∉ insert y T from
    ⟨(q.full d.occurs).sub d.triangle.hx,xout⟩)
  have hits : 3 ≤ degIn G (insert y T) x := by
    rw [← d.triangle.size]
    exact card_le_card (show T ⊆ anchors G (insert y T) x from
      fun _ h => mem_anchors.mpr ⟨mem_insert_of_mem h,(d.adjacent h).symm⟩)
  obtain ⟨i,L,a,label,no⟩ := (t.stable m).flip.three_overlap m t.filled.flip r row hits
  obtain ⟨u,ul,mem⟩ := not_disjoint_iff.mp no
  rcases mem_insert.mp mem with rfl | ut
  · exact q.candidate_off Y s _ d.right i L a label ul
  exact d.off q m ut s i L a label ul

theorem partner_site : Y ≠ Z := by
  rintro rfl
  exact d.partner_edge e q m yz (M.nodes.clique Y d.right e.right yz)

end BK9.V3.Slots.MovingTerminal
