import ParallelSeven

/-! # XI §3. No static obstruction -/

namespace BK9.V3.Static
open Finset SimpleGraph Requests
variable {V : Type*} [DecidableEq V] [Finite V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S C Q T F : Finset V} {P : Finset (Finset V)} {x y v w a : V}

namespace Tight
variable (m : Tight G S P)
include m

theorem singleton_seven (one : (sevenHighs G S P).card = 1)
    (low : (eightLows G S P).card = 1) : False := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (sevenHighs G S P).card by omega)
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (eightLows G S P).card by omega)
  have lo := (mem_filter.mp hw).1
  have k := ((toCliques m.toStatic).extra_eight hw).1
  rw [m.none lo] at k
  have := m.low_charge lo
  obtain ⟨a,ah,e⟩ := degIn_pos_iff.mp (show 0 < receipts G S P w by omega)
  have eq : sevenHighs G S P = {x,x} := by
    rw [insert_eq_of_mem (mem_singleton_self _)]
    exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr hx) (by simp [one])).symm
  have r : Reservation G S P {x,a} ∅ x x :=
    ⟨m,(card_insert_le _ _).trans (by simp),
      insert_subset (mem_filter.mp hx).1 (singleton_subset_iff.mpr ah),
      by rw [eq];simp,eq,.inl rfl,.inl rfl⟩
  obtain ⟨B,i,b⟩ := r.allocate
  have j : Merge G S P {x,a} ∅ x x B i :=
    ⟨b,fun u hu v hv _ => card_le_one.mp one.le u hu v hv⟩
  exact j.one_eight_low hw ah e rfl

omit [Finite V] in
theorem reserve (eq : sevenHighs G S P = {x,y}) (ne : x ≠ y) :
    ∃ C, Reservation G S P (sevenHighs G S P) C x y := by
  have small : (sevenHighs G S P).card ≤ 2 := by rw [eq,card_pair ne]
  by_cases zero : degIn G (ungrouped S P) x = 0
  · exact ⟨∅,m,small,filter_subset ..,Subset.rfl,eq,.inl rfl,.inr (.inr zero)⟩
  obtain ⟨v,hv,e⟩ := degIn_pos_iff.mp (Nat.pos_of_ne_zero zero)
  obtain ⟨C,p,h⟩ := component_exists G hv
  have xh : x ∈ sevenHighs G S P := by rw [eq];simp
  exact ⟨C,m,small,filter_subset ..,Subset.rfl,eq,
    .inr ⟨p,mem_touching.mpr ⟨(mem_filter.mp xh).1,v,h,e⟩⟩,.inr (.inl p.nonempty)⟩

theorem impossible : False := by
  rcases m.split_seven with ⟨one,low⟩ | ⟨two,none⟩
  · exact m.singleton_seven one low
  obtain ⟨x,y,ne,eq⟩ := card_eq_two.mp two
  obtain ⟨C,r⟩ := m.reserve eq ne
  obtain ⟨B,i,b⟩ := r.allocate
  by_cases same : group P x = group P y
  · exact b.parallel same ne
  have inj : Set.InjOn (group P) ↑(sevenHighs G S P) := by
    apply card_image_iff.mp
    rw [two,eq,image_insert,image_singleton,card_pair same]
  exact Merge.no_eight_low ⟨b,inj⟩ none

end Tight

/-- The final static obstruction of XII §3 cannot occur. -/
theorem impossible (m : Static G S P) : False := by
  obtain ⟨H,d,A,B,k⟩ := minimum m
  have zero : extras H A B (lowPart H 4 A) = 0 := by
    have := k.counts
    have := k.low_potential
    omega
  exact Tight.impossible ⟨k,zero⟩

end BK9.V3.Static
