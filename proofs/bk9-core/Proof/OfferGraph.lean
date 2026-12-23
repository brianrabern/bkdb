import LockSeven
import SharedSets

/-! # XI §3. Exterior incidences after reserving one contact -/

namespace BK9.V3.Static
open Finset SimpleGraph Requests
variable {V : Type*} [DecidableEq V] [Finite V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S C Q T F : Finset V} {P : Finset (Finset V)} {x y v w a : V}

def offers (G : SimpleGraph V) (P : Finset (Finset V)) (F C : Finset V) (x : V) :
    SimpleGraph V where
  Adj v u := (exterior G P).Adj v u ∧
    (v ∈ F → group P u = ∅) ∧ (u ∈ F → group P v = ∅) ∧
    (v = x → u ∉ C) ∧ (u = x → v ∉ C)
  symm := by
    constructor
    rintro _ _ ⟨e,h,k,f,g⟩
    exact ⟨e.symm,k,h,g,f⟩
  loopless := by constructor; exact fun _ h => h.1.ne rfl

instance offersDecidable (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finset (Finset V)) (F C : Finset V) (x : V) :
    DecidableRel (offers G P F C x).Adj := fun v u => inferInstanceAs
  (Decidable ((exterior G P).Adj v u ∧
    (v ∈ F → group P u = ∅) ∧ (u ∈ F → group P v = ∅) ∧
    (v = x → u ∉ C) ∧ (u = x → v ∉ C)))

structure Reservation (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (P : Finset (Finset V)) (F C : Finset V) (x y : V) : Prop extends Tight G S P where
  small : F.card ≤ 2
  high : F ⊆ highs G S
  forbidden : sevenHighs G S P ⊆ F
  pair : sevenHighs G S P = {x,y}
  reserved : C = ∅ ∨ Component G (ungrouped S P) C ∧ x ∈ touching G (highs G S) C
  budget : x = y ∨ C.Nonempty ∨ degIn G (ungrouped S P) x = 0

namespace Reservation
variable (m : Reservation G S P F C x y)
include m

omit [Finite V] in
theorem left : x ∈ sevenHighs G S P := by rw [m.pair];simp

omit [Finite V] in
theorem right : y ∈ sevenHighs G S P := by rw [m.pair];simp

theorem capacity (hi : v ∈ highs G S) :
    degIn (offers G P F C x) (lowPart G 4 S) v ≤ 2 + if v = y then 1 else 0 := by
  have sub : anchors (offers G P F C x) (lowPart G 4 S) v ⊆ anchors (exterior G P) S v := by
    intro z hz
    obtain ⟨lo,e⟩ := mem_anchors.mp hz
    exact mem_anchors.mpr ⟨(mem_filter.mp lo).1,e.1⟩
  have k := card_le_card sub
  change _ ≤ degIn (exterior G P) S v at k
  rw [m.exterior_degree hi,charge,ite_eq_left hi] at k
  rw [degIn]
  by_cases big : (group P v).card = 4
  · omega
  have three := ((toCliques m.toStatic).three_or_four m.zero (m.group_mem hi)).resolve_right big
  have h : v ∈ sevenHighs G S P := mem_filter.mpr ⟨hi,three⟩
  by_cases eq : v = y
  · rw [ite_eq_left eq];omega
  rw [m.pair,mem_insert,mem_singleton] at h
  have vx := h.resolve_right eq
  subst v
  rcases m.budget with e | pos | zero
  · contradiction
  · obtain ⟨p,hit⟩ := m.reserved.resolve_left pos.ne_empty
    obtain ⟨_,z,hz,e⟩ := mem_touching.mp hit
    have less : anchors (offers G P F C x) (lowPart G 4 S) x ⊂ anchors (exterior G P) S x := by
      refine ⟨sub,fun no => ?_⟩
      have k := no (mem_anchors.mpr ⟨(mem_filter.mp (p.sub hz)).1,e,
        ungrouped_out (p.sub hz) (m.group_mem hi)⟩)
      exact (mem_anchors.mp k).2.2.2.2.1 rfl hz
    have lt := card_lt_card less
    change _ < degIn (exterior G P) S x at lt
    rw [m.exterior_degree hi,charge,ite_eq_left hi] at lt
    omega
  have le : degIn (offers G P F C x) (lowPart G 4 S) x ≤ degIn G (ungrouped S P) x := by
    apply card_le_card
    intro z hz
    obtain ⟨lo,e⟩ := mem_anchors.mp hz
    exact mem_anchors.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp lo).1,e.2.1 (m.forbidden m.left)⟩,e.1.1⟩
  rw [degIn] at le
  omega

omit [Finite V] in
theorem seven_input (q : Q ∈ sevens P) :
    2 ≤ crossing (offers G P F C x) (highs G S) (Q ∩ lowPart G 4 S) := by
  obtain ⟨qp,three⟩ := mem_filter.mp q
  let H := Q ∩ highs G S
  let L := Q ∩ lowPart G 4 S
  have sub : H ⊆ F := by
    intro u hu
    obtain ⟨uq,hi⟩ := mem_inter.mp hu
    exact m.forbidden (mem_filter.mpr ⟨hi,by rw [m.group_eq qp uq,three]⟩)
  have pos : 0 < H.card := by
    obtain ⟨u,uq,hi⟩ := m.contains Q qp
    exact card_pos.mpr ⟨u,mem_inter.mpr ⟨uq,hi⟩⟩
  have split : H.card + L.card = 3 := by
    have dis : Disjoint H L := Disjoint.mono inter_subset_right inter_subset_right StaticCore.high_low
    rw [← card_union_of_disjoint dis,show H ∪ L = Q by
      unfold H L;rw [← inter_union_distrib_left,m.partition,inter_eq_left.mpr (m.support Q qp)],three]
  have k := card_sdiff_add_card_eq_card sub
  have := m.small
  have row (v) (hv : v ∈ L) : H.card ≤ degIn (offers G P F C x) (highs G S) v := by
    obtain ⟨vq,lo⟩ := mem_inter.mp hv
    have no : v ∉ F := fun f => disjoint_left.mp StaticCore.high_low (m.high f) lo
    have ne : v ≠ x := by rintro rfl;exact no (m.forbidden m.left)
    have cover : anchors (exterior G P) (highs G S) v ⊆
        anchors (offers G P F C x) (highs G S) v ∪ (F \ H) := by
      intro u hu
      obtain ⟨hi,e⟩ := mem_anchors.mp hu
      by_cases uf : u ∈ F
      · exact mem_union_right _ (mem_sdiff.mpr ⟨uf,fun h =>
          e.2 ((m.group_eq qp vq).symm ▸ (mem_inter.mp h).1)⟩)
      have un : u ≠ x := by rintro rfl;exact uf (m.forbidden m.left)
      exact mem_union_left _ (mem_anchors.mpr ⟨hi,e,fun h => (no h).elim,fun h => (uf h).elim,
        fun h => (ne h).elim,fun h => (un h).elim⟩)
    have zero := ((toCliques m.toStatic).extra_seven lo qp vq three).1.trans (m.none lo)
    have count := m.low_charge lo
    have le : receipts G S P v ≤ degIn (offers G P F C x) (highs G S) v + (F \ H).card :=
      (card_le_card cover).trans (card_union_le ..)
    omega
  have sum := sum_le_sum (s := L) row
  rw [sum_const,smul_eq_mul] at sum
  change 2 ≤ ∑ v ∈ L, degIn (offers G P F C x) (highs G S) v
  apply le_trans _ sum
  rcases (show H.card = 1 ∨ H.card = 2 by omega) with h | h <;> rw [h] <;> omega

theorem cycle_input (p : Component G (ungrouped S P) T) :
    2 * (if T = C then 2 else 3) ≤ crossing (offers G P F C x) (highs G S) T := by
  have cd := m.cycle_data p
  have six : crossing (exterior G P) (highs G S) T = 6 := by
    have row (v) (hv : v ∈ T) : degIn (exterior G P) (highs G S) v = 2 := by
      have free := p.sub hv
      have lo := cd.comp.sub hv
      have k := m.low_charge lo
      rw [← free_extra free,m.none lo,Nat.add_zero] at k
      exact k
    rw [crossing,sum_congr rfl row,sum_const,smul_eq_mul,cd.conclusion.1]
  have row (v) (_ : v ∈ highs G S) :
      degIn (exterior G P) T v ≤ degIn (offers G P F C x) T v +
        (if v = x then (if T = C then 2 else 0) else 0) := by
    by_cases b : v = x ∧ T = C
    · rw [ite_eq_left b.1,ite_eq_left b.2]
      have le : degIn (exterior G P) T v ≤ degIn G T v := by
        apply card_le_card
        exact fun _ h => mem_anchors.mpr ⟨(mem_anchors.mp h).1,(mem_anchors.mp h).2.1⟩
      have := m.no_full_contact cd (show v ∈ highs G S by rw [b.1];exact (mem_filter.mp m.left).1)
      omega
    apply le_trans _ (Nat.le_add_right ..)
    apply card_le_card
    intro z hz
    obtain ⟨zt,e⟩ := mem_anchors.mp hz
    have out : z ∉ F := fun f => disjoint_left.mp StaticCore.high_low (m.high f) (cd.comp.sub zt)
    have ne : z ≠ x := by rintro rfl;exact out (m.forbidden m.left)
    refine mem_anchors.mpr ⟨zt,e,fun _ => (mem_filter.mp (p.sub zt)).2,
      fun f => (out f).elim,?_,fun h => (ne h).elim⟩
    intro vx zc
    rcases m.reserved with emp | ⟨pc,_⟩
    · simp [emp] at zc
    exact b ⟨vx,p.unique pc zt zc⟩
  rw [crossing_comm,crossing] at six ⊢
  have k := sum_le_sum (s := highs G S) row
  rw [sum_add_distrib,sum_ite_eq',ite_eq_left (mem_filter.mp m.left).1,six] at k
  split_ifs at * <;> omega

end Reservation
end BK9.V3.Static
