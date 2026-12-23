import TerminalContact

/-! # XIII §1. Differing triangles force a seven -/
namespace BK9.V3.Slots.MovingTerminal
open Finset SimpleGraph HighLabels BK9.V3.Partition
variable {A N V : Type*} [DecidableEq V] [Fintype V]
    {F : Restriction A N V} {G J I : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel J.Adj] [DecidableRel I.Adj]
    {s t : A} {S T W U : Finset V} {P Q : Finset (Finset V)}
    {x y z u w c v : V} {X Y Z : N} {M : MovingFamily G F}
    (d : MovingTerminal M s J S P T x y X Y)
    (e : MovingTerminal M t I W Q U x z X Z)
    (cu : c ∈ U) (ct : c ∉ T)
include d e cu ct

theorem rest_common : U.erase c ⊆ T := by
  obtain ⟨u,hu⟩ := MovingFamily.intersecting_rows d.occurs d.triangle e.occurs e.triangle
  obtain ⟨ut,uu⟩ := mem_inter.mp hu
  intro a ha
  by_contra no
  obtain ⟨ac,au⟩ := mem_erase.mp ha
  obtain ⟨B,h⟩ := M.primary s
  exact ac ((M.inputs d.occurs).witness.only_spare h (M.bound _)
    (mem_filter.mp (d.triangle.low ut)).1 (d.extra_row e ut uu cu ct)
    (d.extra_row e ut uu au no))

theorem new_contact (ut : u ∈ T) (uu : u ∈ U)
    (wn : w ∈ F.family.pool Z) (wh : w ∈ F.H s) (uw : G.Adj u w) : w = y := by
  have hit := (mem_anchors.mpr ⟨wh,uw⟩ : w ∈ anchors G (F.H s) u)
  rw [(d.row_gain e ut uu cu ct).2] at hit
  have old := (mem_insert.mp hit).resolve_left fun eq => e.outside cu Z (eq ▸ wn)
  rcases d.record ut old with h | h | h
  · exact (e.diff (Displays.pool_unique e.left (h ▸ wn))).elim
  · exact h
  exact (d.outside h Z wn).elim

variable (yz : y ≠ z) (later : LaterComparisons M)
include yz later

theorem forced_member (ut : u ∈ T) (uu : u ∈ U) : u ∈ (F.site Z).carrier := by
  have uz := e.swap.adjacent uu
  have zb : z ∉ F.H s := fun zh => yz (d.new_contact e cu ct ut uu e.right zh uz).symm
  exact later.opposite_at (d.fixed ut s) (d.outside ut) (d.row_gain e ut uu cu ct).1 e.right zb uz
    (.terminal d.occurs d.triangle ut d.left d.right)

theorem force_seven :
    Z = Y ∧ (F.site Y).seven = true ∧
      ∃ u ∈ T, u ∈ (F.site Y).carrier ∧ GainFive G (F.H s) u ∧ anchors G (F.H s) u ⊆ S := by
  obtain ⟨u,v,uv,eq⟩ := card_eq_two.mp (show (U.erase c).card = 2 by
    rw [card_erase_of_mem cu,e.triangle.size])
  have um : u ∈ U.erase c := by rw [eq]; simp
  have vm : v ∈ U.erase c := by rw [eq]; simp
  have ut := d.rest_common e cu ct um
  have vt := d.rest_common e cu ct vm
  have uu := mem_of_mem_erase um
  have vu := mem_of_mem_erase vm
  have uz := d.forced_member e cu ct yz later ut uu
  have vz := d.forced_member e cu ct yz later vt vu
  obtain ⟨w,wo⟩ := MovingFamily.occupied_nonempty F s Z
  have wz := F.family.within s Z wo
  have wy := d.new_contact e cu ct ut uu wz (mem_inter.mp wo).2
    (later.member wo (d.fixed ut s) uz (d.outside ut))
  have same := Displays.pool_unique (show y ∈ F.family.pool Z from wy ▸ wz) d.right
  subst Z
  obtain ⟨gain,contacts⟩ := d.row_gain e ut uu cu ct
  refine ⟨rfl,M.three_members d.swap.high uz vz (d.fixed ut s) (d.fixed vt s)
    (d.swap.triangle.first _ ut).ne (d.swap.triangle.first _ vt).ne uv,u,ut,uz,gain,?_⟩
  rw [contacts]
  exact insert_subset (d.other_row e cu) (filter_subset _ _)

end BK9.V3.Slots.MovingTerminal
