import DifferentLow

/-! # The exceptional node Z can only be an ordinary special discard -/

namespace BK9.V3.Slots.MarkedSide
open Finset SimpleGraph HighLabels BK9.V3.Partition Displays.WitnessPlacement
open scoped Classical
variable {A N V : Type*} [DecidableEq V] [Fintype V]
    {F : Restriction A N V} {G J : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel J.Adj]
    {s : A} {S U T : Finset V} {P : Finset (Finset V)}
    {p y x z a b c : V} {X Z : N} {M : MovingFamily G F} {blocked : N → Finset V}
    (f : MarkedSide M s J S P U T p y x z a b c X Z)
    (e : LaterComparisons M) (test : LabelTests M) (re : Reentry M)
    (uniq : M.PartnerUnique)
include f e test re uniq

theorem no_partner (az : a ∈ F.family.pool Z) :
    ¬ ∃ d, (M.displays uniq).partner a d := by
  rintro ⟨d,pair⟩
  by_cases opt : ∃ k, d ∈ F.family.pool k
  · obtain ⟨k,dk⟩ := opt
    obtain ⟨t,I,inst,W,Q,R,occ,d'⟩ := pair
    rcases f.shape.z_case (f.za_if_a az) with ⟨xc,_⟩ | ⟨xb,zc⟩
    · exact f.no_same az e.toEndPlacement xc test re occ d' (f.pair_rows az occ d' e.toEndPlacement test).2
    · exact f.no_different az e test xb zc occ d' dk uniq
  exact f.not_red_a az e.toEndPlacement test uniq ⟨d,pair,fun k dk => opt ⟨k,dk⟩⟩

variable [Fintype N] [DecidableEq N] (sol : Matching.Solution F.family (M.displays uniq).matching blocked s)

theorem ordinary_plain (az : a ∈ F.family.pool Z)
    (exc : (M.displays uniq).matching.kind Z = .exceptional) :
    F.family.occupied s Z = {z,a} ∧ (F.site Z).seven = false ∧
      (F.family.pool Z).card = 3 ∧ M.plain Z a := by
  let D := M.displays uniq
  have za := f.za_if_a az
  have zp := D.member_of_partner f.right.2 f.left.2 (show D.partner z x from ⟨s,M.reverse f.pair⟩)
  obtain ⟨ao,ar⟩ := D.never_used (n := Z) (f.no_partner e test re uniq az)
  have nb : b ∉ F.family.pool Z := by
    intro bz
    obtain ⟨bo,br⟩ := D.never_used (n := Z) (f.swap.no_partner e test re uniq bz)
    have eq : F.family.occupied s Z = {z,a,b} :=
      Subset.antisymm f.candidates_Z (insert_subset (F.family.high_mem _ _ _ f.right)
        (insert_subset (f.aZ az) (singleton_subset_iff.mpr (f.swap.aZ bz))))
    have full : F.family.occupancy Z = 3 := by
      rw [← F.family.size s,eq,card_eq_three.mpr ⟨_,_,_,za.ne,f.shape.swap.right_ne.symm,f.shape.ab,rfl⟩]
    have reg := D.full_regular full zp az bz za.ne f.shape.swap.right_ne.symm f.shape.ab
      (D.strong_sub_red ar) (D.strong_sub_red br)
    exact bo (D.full_forces full exc reg az bz f.shape.ab ao)
  have eq : F.family.occupied s Z = {z,a} := by
    apply Subset.antisymm _ (insert_subset (F.family.high_mem _ _ _ f.right)
      (singleton_subset_iff.mpr (f.aZ az)))
    intro i hi
    have row := f.candidates_Z hi
    simp only [mem_insert,mem_singleton] at row ⊢
    exact row.imp_right fun k => k.resolve_right fun h => nb (h ▸ F.family.within s Z hi)
  have two : F.family.occupancy Z = 2 := by rw [← F.family.size s,eq,card_pair za.ne]
  obtain ⟨sz,ord,red | plain | ⟨_,ep⟩⟩ := D.two_exception two exc zp az za.ne
  · exact (ar red).elim
  · exact ⟨eq,ord,sz,plain⟩
  · exact (ao ep).elim

include sol

theorem last_special :
    ∃ l r, MarkedSide M s J S P U T p y x z l r c X Z ∧
      F.family.occupied s Z = {z,l} ∧ (F.site Z).seven = false ∧
      (F.family.pool Z).card = 3 ∧ M.plain Z l := by
  let D := M.displays uniq
  have safe := f.x_safe uniq sol (f.no_full uniq sol e test.fixed)
  have exc := (D.pair_pressure sol f.right.2 f.left.2 (M.reverse f.pair) safe).1
  by_cases az : a ∈ F.family.pool Z
  · exact ⟨a,b,f,f.ordinary_plain e test re uniq az exc⟩
  by_cases bz : b ∈ F.family.pool Z
  · exact ⟨b,a,f.swap,f.swap.ordinary_plain e test re uniq bz exc⟩
  exact (D.one_safe (f.z_one az bz) exc).elim

end BK9.V3.Slots.MarkedSide
