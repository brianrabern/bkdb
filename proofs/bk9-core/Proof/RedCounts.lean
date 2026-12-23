import DisplaySlots

/-! # Candidate counts at an isolated terminal tip, XV §4 -/

namespace BK9.V3.Slots
open Finset SimpleGraph
open scoped Classical

namespace Node
variable {V : Type*} [DecidableEq V] {pool H : Finset V}
    {a d : ℕ} {x : V} (P : Node pool a)

/-- At most one occupied candidate is nonred. That candidate is x.
If all occupied candidates are moving highs at the chosen state,
they avoid the reservation together. -/
theorem extras_red (deg : d ≤ P.eligible.card) (size : H.card = a)
    (sub : H ⊆ pool) (hx : x ∈ H) (nx : x ∉ P.red)
    (red : H.erase x ⊆ P.red) (safe : Disjoint H P.reserve) :
    P.kind d ≠ .exceptional := by
  have count := card_erase_add_one hx
  have lower := card_le_card red
  have upper := deg.trans (show P.eligible.card ≤ (pool \ P.red).card from card_le_card sdiff_subset)
  rw [card_sdiff_of_subset P.red_sub] at upper
  have sizes := P.sizes
  intro h
  rcases (P.exceptional_iff _).mp h with (⟨s,one,_⟩ | dbl) | k | k
  · have := s.1
    have eq := eq_of_subset_of_card_le red (by omega)
    have banned : P.reserve = P.red := by
      rw [reserve,ite_eq_left s,ite_eq_right (by omega : ¬ 2 ≤ P.red.card)]
    obtain ⟨z,hz⟩ := s.2.2
    exact Finset.disjoint_left.mp safe (mem_erase.mp (eq.symm ▸ hz : z ∈ H.erase x)).2
      (banned.symm ▸ hz)
  · have := dbl.1
    have ns : ¬ P.single := fun s => by have := s.1; omega
    rw [reserve,ite_eq_right ns,dite_eq_left dbl] at safe
    split at safe
    · exact Finset.disjoint_left.mp safe hx (mem_sdiff.mpr ⟨sub hx,nx⟩)
    · have eq := eq_of_subset_of_card_le red (by omega)
      apply Finset.disjoint_left.mp safe _ (mem_singleton_self _)
      apply mem_of_mem_erase
      rw [eq]
      exact Classical.choose_spec _
  · omega
  · omega

theorem seven_two (sev : P.seven = true) (two : a = 2) : P.kind d ≠ .exceptional := by
  have count : pool.card = 4 := (P.sizes.resolve_right (fun h => by simp [sev] at h)).2.1
  intro h
  rcases (P.exceptional_iff _).mp h with (⟨_,_,k⟩ | dbl) | k | k
  · omega
  · have := dbl.1; omega
  · omega
  · omega

end Node

namespace Displays
variable {V N A : Type*} [DecidableEq V] [Fintype V] [Fintype N] [DecidableEq N]
    {G K : SimpleGraph V} {F : Restriction A N V} (D : Displays G F)
    {s : A} {blocked : N → Finset V} {x y : V} {n m : N}

theorem red_extras (sol : Matching.Solution F.family D.matching blocked s)
    (hx : F.family.high s n x) (hy : F.family.high s m y) (pair : D.pair s x y)
    (other : ∀ u ∈ F.family.occupied s n, u ≠ x → F.moving s u ∧ D.red u) :
    ¬ D.exceptional x := by
  have xe := D.eligible (show x ∈ F.family.pool n from hx.2)
    (show y ∈ F.family.pool m from hy.2) (show D.partner x y from ⟨s,pair⟩)
  have xh := F.family.high_mem s n x hx
  have nx := (mem_sdiff.mp (mem_sdiff.mp xe).1).2
  rw [D.exceptional_iff (show x ∈ F.family.pool n from hx.2)]
  apply (D.node n).extras_red (D.matching.degree_le n) (F.family.size s n)
    (F.family.within s n) xh nx
  · intro u hu
    obtain ⟨ne,hu⟩ := mem_erase.mp hu
    exact mem_filter.mpr ⟨F.family.within s n hu,(other u hu ne).2⟩
  · apply Finset.disjoint_left.mpr
    intro u hu
    by_cases eq : u = x
    · subst u; exact sol.unreserved n x hx
    exact sol.unreserved n u ⟨(other u hu eq).1,F.family.within s n hu⟩

theorem seven_pair (seven : (F.site n).seven = true) (two : F.family.occupancy n = 2)
    (hx : x ∈ F.family.pool n) (hy : y ∈ F.family.pool n) :
    ¬ D.exceptional x ∧ ¬ D.exceptional y := by
  have ne : D.matching.kind n ≠ .exceptional := (D.node n).seven_two seven two
  exact ⟨mt (D.exceptional_iff hx).mp ne,mt (D.exceptional_iff hy).mp ne⟩

end Displays
end BK9.V3.Slots
