import SevenSelection

/-! # XI §3. Extending the colours of allocated high positions -/

namespace BK9.V3.Static
open Finset SimpleGraph Requests
variable {V : Type*} [DecidableEq V] [Finite V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S C Q T F : Finset V} {P : Finset (Finset V)} {x y v w a : V}

variable {B : Finset V → Finset V} {i : Finset V → V} {c : V → ℕ}

namespace Allocation
variable (m : Allocation G S P F C x y B i)
include m

omit [Finite V] in
theorem sub (T) : B T ⊆ highs G S := fun _ h => (mem_touching.mp (m.valid T _ h).2).1

omit [Finite V] in
theorem empty (bad : ¬ Component G (ungrouped S P) T) : B T = ∅ :=
  eq_empty_iff_forall_notMem.mpr (fun v h => bad (m.valid T v h).1)

omit [Finite V] in
theorem three (T) : (B T).card ≤ 3 := by
  by_cases p : Component G (ungrouped S P) T
  · rw [m.count T p];split <;> decide
  rw [m.empty p,card_empty];decide

omit [Finite V] in
theorem two : (B C).card ≤ 2 := by
  by_cases p : Component G (ungrouped S P) C
  · rw [m.count C p,ite_eq_left rfl]
  rw [m.empty p,card_empty];decide

theorem eight_budget (T Q : Finset V) :
    ((B T ∩ eightHighs G S P).filter (fun v => group P v = Q)).card ≤ 1 := by
  apply card_le_one.mpr
  intro u hu v hv
  obtain ⟨k,eq⟩ := mem_filter.mp hu
  obtain ⟨ut,eu⟩ := mem_inter.mp k
  obtain ⟨l,same⟩ := mem_filter.mp hv
  have vt := (mem_inter.mp l).1
  have p := m.cycle_data (m.valid T u ut).1
  have hit : B T ⊆ touching G (S \ T) T := by
    intro z hz
    obtain ⟨hi,e⟩ := mem_touching.mp (m.valid T _ hz).2
    exact mem_touching.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp hi).1,
      fun f => disjoint_left.mp StaticCore.high_low hi (p.comp.sub f)⟩,e⟩
  have q : group P u ∈ eights P := mem_filter.mpr ⟨m.group_mem (m.sub T ut),(mem_filter.mp eu).2⟩
  exact p.one_per_eight q (hit ut) (hit vt) (m.high_self (m.sub T ut))
    (by rw [eq,← same];exact m.high_self (m.sub T vt))

omit [Finite V] in
theorem many (T) (p : Component G (ungrouped S P) T)
    (inj : ∀ U, Set.InjOn c ↑(B U)) (diff : ∀ v ∈ B C, c v ≠ c x) :
    3 ≤ ((touching G (highs G S) T).image c).card := by
  have le : B T ⊆ touching G (highs G S) T := fun _ h => (m.valid T _ h).2
  have eq := m.count T p
  by_cases same : T = C
  · subst T
    have hit := (m.reserved.resolve_left p.nonempty.ne_empty).2
    have no : c x ∉ (B C).image c := by
      intro h
      obtain ⟨v,hv,e⟩ := mem_image.mp h
      exact diff v hv e
    have k := card_le_card (image_subset_image (f := c) (insert_subset hit le))
    rw [image_insert,card_insert_of_notMem no,card_image_of_injOn (inj C),eq,ite_eq_left rfl] at k
    exact k
  have k := card_le_card (image_subset_image (f := c) le)
  rw [card_image_of_injOn (inj T),eq,ite_eq_right same] at k
  exact k

theorem finish (col : GroupColour P (highs G S) c)
    (inj : ∀ T, Set.InjOn c ↑(B T)) (diff : ∀ v ∈ B C, c v ≠ c x)
    (copy : ∀ Q ∈ sevens P, ∃ z ∈ Q, z ∈ highs G S ∧ c z = c (i Q))
    (eight : ∀ w ∈ eightLows G S P, Repeat G S c w) : False := by
  apply m.critical.bad
  apply extend_mixed Subset.rfl (m.colour_high col)
  rw [m.outside]
  intro T p
  obtain ⟨v,hv⟩ := p.nonempty
  by_cases free : v ∈ ungrouped S P
  · obtain ⟨U,q,vu⟩ := component_exists G free
    have eq := p.unique (m.whole q) hv vu
    subst T
    exact .inr ⟨(m.cycle_data q).regular,m.many U q inj diff⟩
  left
  obtain ⟨q,vq⟩ := m.on_group (mem_sdiff.mpr ⟨(mem_filter.mp (p.sub hv)).1,free⟩)
  rcases (toCliques m.toStatic).three_or_four m.zero q with three | four
  · have h : group P v ∈ sevens P := mem_filter.mpr ⟨q,three⟩
    obtain ⟨z,zq,zh,eq⟩ := copy _ h
    obtain ⟨ha,_,w,hw,e⟩ := m.supply _ h
    obtain ⟨wq,lo⟩ := mem_inter.mp hw
    have wt : w ∈ T := by
      by_cases ne : v = w
      · exact ne ▸ hv
      exact p.closed _ hv _ lo (m.clique _ q v vq w wq ne)
    exact ⟨w,wt,m.copies lo zh (by rw [m.group_eq q wq];exact zq) (mem_filter.mp ha).1 e eq⟩
  exact ⟨v,hv,eight v (mem_filter.mpr ⟨p.sub hv,four⟩)⟩

end Allocation
end BK9.V3.Static
