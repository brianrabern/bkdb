import LastSlots

/-! # Full nodes and the special reservation, XV §§5.1–6 -/

namespace BK9.V3.Slots.Displays
open Finset SimpleGraph
open scoped Classical
variable {V N A : Type*} [DecidableEq V] [Fintype V] [DecidableEq N] [Fintype N]
    {G : SimpleGraph V} {F : Restriction A N V} (D : Displays G F)
    {x y z : V} {n k : N} {s : A} {blocked : N → Finset V}

theorem full_regular (three : F.family.occupancy n = 3) (hx : x ∈ D.endpoints n)
    (hy : y ∈ F.family.pool n) (hz : z ∈ F.family.pool n)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (ny : y ∉ (D.node n).strong) (nz : z ∉ (D.node n).strong) :
    ¬ (D.node n).special := by
  rintro (⟨single,_,_⟩ | dbl)
  · have := single.1; omega
  have bound : (F.family.pool n).card ≤ 4 := by have := F.pool_sizes n; omega
  have nx := (D.endpoint_free hx).2.2.2
  have ext : (D.node n).strong ⊆ F.family.pool n \ {x,y,z} := by
    intro u hu
    refine mem_sdiff.mpr ⟨(D.node n).red_sub ((D.node n).strong_sub hu),?_⟩
    simp only [mem_insert,mem_singleton]
    rintro (rfl | rfl | rfl)
    · exact nx hu
    · exact ny hu
    · exact nz hu
  have sub : ({x,y,z} : Finset V) ⊆ F.family.pool n :=
    insert_subset (D.endpoint_free hx).1 (insert_subset hy (singleton_subset_iff.mpr hz))
  have le := dbl.2.1.trans (card_le_card ext)
  rw [card_sdiff_of_subset sub,card_eq_three.mpr ⟨_,_,_,xy,xz,yz,rfl⟩] at le
  omega

theorem full_forces (three : F.family.occupancy n = 3) (exc : D.matching.kind n = .exceptional)
    (reg : ¬ (D.node n).special) (hy : y ∈ F.family.pool n) (hz : z ∈ F.family.pool n)
    (yz : y ≠ z) (unused : y ∉ D.endpoints n) : z ∈ D.endpoints n := by
  have size : (F.family.pool n).card ≤ 4 := by have := F.pool_sizes n; omega
  rcases ((D.node n).exceptional_iff _).mp exc with sp | m | m
  · exact (reg sp).elim
  · omega
  · exact D.endpoint_near_full (by omega) hy unused (mem_erase.mpr ⟨yz.symm,hz⟩)

theorem never_used (off : ¬ ∃ u, D.partner x u) :
    x ∉ D.endpoints n ∧ ¬ D.red x := by
  constructor
  · intro mem
    obtain ⟨u,_,p⟩ := D.endpoint_pair mem
    exact off ⟨u,p⟩
  · rintro ⟨u,p,_⟩
    exact off ⟨u,p⟩

omit [Fintype V] [DecidableEq N] [Fintype N] in
theorem strong_sub_red (nr : ¬ D.red x) : x ∉ (D.node n).strong := by
  intro mem
  exact nr (mem_filter.mp ((D.node n).strong_sub mem)).2

end BK9.V3.Slots.Displays
