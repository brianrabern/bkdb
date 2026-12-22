import PartnerCoverage
import PartnerSite

/-! # XIII §2. The third site gives the reentry test at an actual common row -/
namespace BK9.V3.Partition.MovingSystem
open Finset SimpleGraph Slots
variable {V : Type} [DecidableEq V] [Fintype V] {G J I : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel J.Adj] [DecidableRel I.Adj]
    (A : MovingSystem G) {s t : A.State} {X Y Z : A.Node}
    {S T W : Finset V} {P Q : Finset (Finset V)} {x y z u : V}
    (later : LaterComparisons A.family) (re : Reentry A.family)
    (d : MovingTerminal A.family s J S P T x y X Y)
    (e : MovingTerminal A.family t I W Q T x z X Z)
    (diff : Y ≠ Z)
include later re d e diff

theorem third_site (ut : u ∈ T) (hit : u ∈ A.carrier Z) : False := by
  rw [← A.carrier_eq] at hit
  obtain ⟨w,wo⟩ := Slots.MovingFamily.occupied_nonempty A.restriction s Z
  have wz := A.restriction.family.within s Z wo
  have fresh : w ∉ anchors J S u := by
    intro old
    rcases d.record ut old with h | h | h
    · exact e.diff (Slots.Displays.pool_unique d.left (h ▸ wz))
    · exact diff (Slots.Displays.pool_unique d.right (h ▸ wz))
    exact d.outside h Z wz
  have low := d.triangle.low ut
  have ux := (d.triangle.first _ ut).symm
  have gain := re.cyclic d.occurs e.occurs e.triangle ut low d.occupied e.right hit wo fresh ux
  have eq := Slots.MovingFamily.gain_contacts d.occurs low gain (mem_inter.mp wo).2
    (later.member wo (d.fixed ut s) hit (d.outside ut)) fresh
  apply re.initiation d.occurs e.occurs e.triangle ut low d.occupied e.right hit wo gain eq ux
  intro a ha
  obtain ⟨au,at'⟩ := mem_erase.mp ha
  exact mem_anchors.mpr ⟨(mem_filter.mp (d.triangle.low at')).1,d.triangle.clique _ ut _ at' au.symm⟩

theorem three_sites (yz : y ≠ z) : False := by
  have sub : insert x T ⊆ (A.restriction.site X).carrier ∩ A.restriction.H s := by
    refine insert_subset (mem_inter.mpr ⟨Displays.WitnessPlacement.in_carrier d.left,
      (mem_inter.mp d.occupied).2⟩) ?_
    intro a ha
    have xmem := (A.covered_row d e yz diff ha).resolve_right (fun alt =>
      alt.elim (A.third_site later re e d diff.symm ha) (A.third_site later re d e diff ha))
    rw [← A.carrier_eq] at xmem
    exact mem_inter.mpr ⟨xmem,d.fixed ha s⟩
  have le := (card_le_card sub).trans (A.family.carrier_limit d.high)
  rw [card_insert_of_notMem d.triangle.x_out,d.triangle.size] at le
  split at le <;> omega

end BK9.V3.Partition.MovingSystem
