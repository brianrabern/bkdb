import FinalNine

/-! # Moving incidences before any removals, XV §§5.1–6 -/

namespace BK9.V3.Slots.Displays
open Finset SimpleGraph
open scoped Classical
variable {V N A : Type*} [DecidableEq V] [Fintype V] [DecidableEq N] [Fintype N]
    {G : SimpleGraph V} {F : Restriction A N V} (D : Displays G F)
    {x y z : V} {n k : N} {s : A} {blocked : N → Finset V}

/-- Rows which occur as endpoints of original moving edges. -/
noncomputable def endpoints (n : N) : Finset V :=
  (D.matching.star n).image (D.candidate n)

theorem count_endpoints (n : N) : (D.endpoints n).card = (D.matching.star n).card := by
  apply card_image_of_injOn
  exact fun e he f _ eq => D.injective n e f (mem_filter.mp he).2 eq

theorem endpoint_eligible (n : N) : D.endpoints n ⊆ (D.node n).eligible := by
  intro u hu
  obtain ⟨e,he,rfl⟩ := mem_image.mp hu
  exact D.incidence _ _ (mem_filter.mp he).2

theorem endpoint_pair (hx : x ∈ D.endpoints n) :
    ∃ y, (∃ k, y ∈ F.family.pool k) ∧ D.partner x y := by
  obtain ⟨e,he,rfl⟩ := mem_image.mp hx
  refine ⟨_,?_,D.paired n e⟩
  unfold other
  split
  · exact ⟨_,D.right_mem e⟩
  · exact ⟨_,D.left_mem e⟩

theorem member_of_partner (hx : x ∈ F.family.pool n) (hy : y ∈ F.family.pool k)
    (pair : D.partner x y) : x ∈ D.endpoints n := by
  obtain ⟨e,ord⟩ := D.edge_of_partner hx hy pair
  have le := D.left_mem e
  have re := D.right_mem e
  apply mem_image.mpr
  rcases ord with h | h
  · rw [h] at le
    have nl := pool_unique hx le
    exact ⟨e,mem_filter.mpr ⟨mem_univ _,.inl nl⟩,by rw [candidate,ite_eq_left nl,h]⟩
  · rw [h] at re
    have nr := pool_unique hx re
    have nl : n ≠ D.left e := nr ▸ (D.distinct e).symm
    exact ⟨e,mem_filter.mpr ⟨mem_univ _,.inr nr⟩,by rw [candidate,ite_eq_right nl,h]⟩

theorem endpoint_free (hx : x ∈ D.endpoints n) :
    x ∈ F.family.pool n ∧ x ∉ (D.node n).red ∧ x ∉ (D.node n).plain ∧
      x ∉ (D.node n).strong := by
  obtain ⟨sub,out⟩ := mem_sdiff.mp (D.endpoint_eligible _ hx)
  obtain ⟨mem,red⟩ := mem_sdiff.mp sub
  exact ⟨mem,red,fun h => out (mem_union_left _ h),fun h => red ((D.node n).strong_sub h)⟩

theorem endpoint_full (size : (F.family.pool n).card = (D.matching.star n).card) :
    F.family.pool n ⊆ D.endpoints n := by
  have sub : D.endpoints n ⊆ F.family.pool n := fun _ h => (D.endpoint_free h).1
  exact (eq_of_subset_of_card_le sub (by rw [D.count_endpoints,size])).symm.subset

theorem endpoint_near_full (size : (F.family.pool n).card ≤ (D.matching.star n).card + 1)
    (hx : x ∈ F.family.pool n) (out : x ∉ D.endpoints n) :
    (F.family.pool n).erase x ⊆ D.endpoints n := by
  have sub : D.endpoints n ⊆ (F.family.pool n).erase x :=
    fun _ h => mem_erase.mpr ⟨fun eq => out (eq ▸ h),(D.endpoint_free h).1⟩
  exact (eq_of_subset_of_card_le sub (by rw [D.count_endpoints,card_erase_of_mem hx]; omega)).symm.subset

theorem two_exception (two : F.family.occupancy n = 2) (exc : D.matching.kind n = .exceptional)
    (hx : x ∈ D.endpoints n) (hy : y ∈ F.family.pool n) (xy : x ≠ y) :
    (F.family.pool n).card = 3 ∧ ((F.site n).seven = false) ∧
    (D.red y ∨ D.plain n y ∨ ((D.matching.star n).card = 3 ∧ y ∈ D.endpoints n)) := by
  obtain ⟨xn,nr,np,_⟩ := D.endpoint_free hx
  have ordinary (sz : (F.family.pool n).card = 3) : (F.site n).seven = false := by
    rcases F.pool_sizes n with h | h
    · omega
    · exact h.1
  rcases ((D.node n).exceptional_iff _).mp exc with (⟨single,_,sz⟩ | dbl) | m | m
  · refine ⟨sz,ordinary sz,?_⟩
    obtain ⟨_,⟨u,pu⟩,⟨v,rv⟩⟩ := single
    have sub := mem_sdiff.mp ((D.node n).plain_sub pu)
    have uv : u ≠ v := fun e => sub.2 (e.symm ▸ rv)
    have xu : x ≠ u := fun e => np (e.symm ▸ pu)
    have xv : x ≠ v := fun e => nr (e.symm ▸ rv)
    have eq : ({x,u,v} : Finset V) = F.family.pool n := by
      apply eq_of_subset_of_card_le (insert_subset xn (insert_subset sub.1
        (singleton_subset_iff.mpr ((D.node n).red_sub rv))))
      rw [card_eq_three.mpr ⟨x,u,v,xu,xv,uv,rfl⟩,sz]
    rw [← eq,mem_insert,mem_insert,mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact (xy rfl).elim
    · exact .inr (.inl (mem_filter.mp pu).2)
    · exact .inl (mem_filter.mp rv).2
  · have := dbl.1; omega
  · exact ⟨m.2.1,ordinary m.2.1,.inr (.inr ⟨m.2.2,D.endpoint_full (m.2.1.trans m.2.2.symm) hy⟩)⟩
  · omega

theorem one_safe (one : F.family.occupancy n = 1) : D.matching.kind n ≠ .exceptional := by
  intro e
  rcases ((D.node n).exceptional_iff _).mp e with (⟨single,_,_⟩ | dbl) | m | m
  · have := single.1; omega
  · have := dbl.1; omega
  · omega
  · omega

theorem one_seven (one : F.family.occupancy n = 1) (seven : (F.site n).seven = true) :
    D.matching.kind n = .sevenOne := by
  have safe := mt ((D.node n).exceptional_iff _).mpr (D.one_safe one)
  change (D.node n).kind _ = _
  rw [Node.kind,ite_eq_right safe,ite_eq_left ⟨seven,one⟩]

theorem pair_pressure (sol : Matching.Solution F.family D.matching blocked s)
    (hx : x ∈ F.family.pool n) (hy : y ∈ F.family.pool k) (pair : D.pair s x y)
    (safe : D.matching.kind k ≠ .exceptional) :
    D.matching.kind n = .exceptional ∧ ((D.node n).special ∨ D.matching.kind k = .half) := by
  obtain ⟨e,edge,live,_⟩ := D.opposing_edge hx hy pair (mt (D.exceptional_iff hy).mp safe)
  exact sol.discard _ _ _ edge live

end BK9.V3.Slots.Displays
