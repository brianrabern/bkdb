import TerminalSeven

/-! # XIII §1. Distinct moving partners have the same triangle -/
namespace BK9.V3.Slots.MovingTerminal
open Finset SimpleGraph HighLabels BK9.V3.Partition Displays.WitnessPlacement
variable {A N : Type*} {V : Type} [DecidableEq V] [Fintype V]
    {F : Restriction A N V} {G J I : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel J.Adj] [DecidableRel I.Adj]
    {s t : A} {S T W U : Finset V} {P Q : Finset (Finset V)}
    {x y z : V} {X Y Z : N} {M : MovingFamily G F}
    (d : MovingTerminal M s J S P T x y X Y)
    (e : MovingTerminal M t I W Q U x z X Z)
    (q : JointFamily M) (m : Reverse.Minimum G)
    (later : LaterComparisons M) (yz : y ≠ z)
include d e q m later yz

theorem same_triangle : T = U := by
  symm
  apply eq_of_subset_of_card_le _ (by rw [d.triangle.size,e.triangle.size])
  intro c cu
  by_contra ct
  obtain ⟨eq,seven,a,at',ay,gain,inside⟩ := d.force_seven e cu ct yz later
  subst Z
  have high := d.swap.high
  have cy := in_carrier d.right
  obtain ⟨u,v,uv,key⟩ := card_eq_two.mp (show (U.erase c).card = 2 by
    rw [card_erase_of_mem cu,e.triangle.size])
  have um : u ∈ U.erase c := by rw [key]; simp
  have vm : v ∈ U.erase c := by rw [key]; simp
  have member {w} (h : w ∈ U.erase c) : w ∈ (F.site Y).carrier ∩ F.H s := by
    have wt := d.rest_common e cu ct h
    exact mem_inter.mpr ⟨d.forced_member e cu ct yz later wt (mem_of_mem_erase h),d.fixed wt s⟩
  have sub : ({y,u,v} : Finset V) ⊆ (F.site Y).carrier ∩ F.H s :=
    insert_subset (mem_inter.mpr ⟨cy,(mem_inter.mp d.swap.occupied).2⟩)
      (insert_subset (member um) (singleton_subset_iff.mpr (member vm)))
  have le := card_le_card sub
  rw [card_eq_three.mpr ⟨_,_,_,(d.swap.adjacent (d.rest_common e cu ct um)).ne.symm,
    (d.swap.adjacent (d.rest_common e cu ct vm)).ne.symm,uv,rfl⟩] at le
  have size : (F.site Y).carrier.card = 7 := by
    have top := (F.site Y).order
    simp [seven] at top
    have := M.nodes.four _ _ _ high
    have := card_sdiff_add_card_inter (F.site Y).carrier (F.H s)
    omega
  exact d.swap.no_seven_gain q m at' cy ay
    ⟨fun _ h _ k => M.nodes.seven _ seven _ h _ k,size⟩ gain inside

end BK9.V3.Slots.MovingTerminal
