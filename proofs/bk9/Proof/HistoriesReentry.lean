import HistoriesInitiation
import InactiveMovingFamily

/-! XV §6. Instantiate all three fields for the actual restricted family
with the original reduced witnesses at the two specified occurrences. -/
namespace BK9.V3.Partition.MovingSystem
open Finset Histories

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] (A : MovingSystem G)

theorem reentry : Slots.Reentry A.family where
  missing := by
    intro s t I W P U l b x u X Y _ o tri hu by' _ pair xl ux out
    rw [A.family_pool] at by'
    rw [A.occupied_eq] at pair
    rw [A.carrier_eq] at out ⊢
    have hx : x ∈ A.pool X ∩ A.H s := by rw [pair]; simp
    have hl : l ∈ A.pool X ∩ A.H s := by rw [pair]; simp
    have d : Histories.Display A t I W U l b X Y :=
      ⟨A.witness o,tri,A.pool_sub X (mem_inter.mp hl).1,A.pool_sub Y by'⟩
    exact d.missing hu xl (A.pool_sub X (mem_inter.mp hx).1)
      (mem_inter.mp hx).2 (mem_inter.mp hl).2 ux out
  cyclic := by
    intro s t J S P I W Q U l b u X Y w _ _ os ot tri hu low lx by' hit wy fresh _
    rw [A.occupied_eq] at lx wy
    rw [A.family_pool] at by'
    rw [A.carrier_eq] at hit
    have d : Histories.Display A t I W U l b X Y :=
      ⟨A.witness ot,tri,A.pool_sub X (mem_inter.mp lx).1,A.pool_sub Y by'⟩
    exact (d.cyclic hu (A.witness os) (mem_filter.mp low).1 hit
      (A.pool_sub Y (mem_inter.mp wy).1) (mem_inter.mp wy).2 fresh).2
  initiation := by
    intro s t J S P I W Q U l b u X Y w _ _ os ot tri hu low lx by' hit wy gain star _ mates
    rw [A.occupied_eq] at lx wy
    rw [A.family_pool] at by'
    rw [A.carrier_eq] at hit
    have d : Histories.Display A t I W U l b X Y :=
      ⟨A.witness ot,tri,A.pool_sub X (mem_inter.mp lx).1,A.pool_sub Y by'⟩
    exact d.initiation hu (A.witness os) low hit (A.pool_sub Y (mem_inter.mp wy).1)
      (mem_inter.mp wy).2 gain star mates

theorem reentry_of_minimum (m : Reverse.Minimum G) :
    ∃ B : MovingSystem G, Slots.Reentry B.family := by
  obtain ⟨B⟩ := exists_of_minimum m
  exact ⟨B,B.reentry⟩

end BK9.V3.Partition.MovingSystem
