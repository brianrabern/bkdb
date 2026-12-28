import ThreeEdges
import CriticalDensity

/-! # Two places at each low suffice

We count contacts with the designated ends directly. No comparison
between different vertices of a triangle is required.
-/

namespace ThreeEdges
open Finset SimpleGraph BK9 BK9.V3
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

structure Census (V : Type) where
  vertices : Finset V
  low : Finset V
  high : Finset V
  independent : Finset V
  pick : V → Finset V
  triangles : Finset V

namespace Census
variable (C : Census V)
def chosen := C.high.biUnion C.pick
def covered := C.chosen ∪ C.triangles
def group := C.high ∪ C.independent
def designated := (C.vertices \ C.low) \ C.group
def pairs := C.designated.card

structure Shape (G : SimpleGraph V) [DecidableRel G.Adj] : Prop where
  critical : CriticalOn G C.vertices
  nonOre : ¬ FiveOreOn G C.vertices
  lows : C.low ⊆ C.vertices
  degree : ∀ v ∈ C.low, degIn G C.vertices v = 4
  other : ∀ v ∈ C.vertices \ C.low, degIn G C.vertices v = 5
  order : (C.vertices \ C.low).card = C.high.card + C.pairs + C.independent.card
  large : 3 ≤ C.high.card
  partners : ∃ R ⊆ C.independent, R.card = C.pairs ∧ ∀ x ∈ C.independent,
    5 ≤ degIn G C.low x + if x ∈ R then 1 else 0
  distinct : Disjoint C.high C.independent
  sees : ∀ x ∈ C.high, ∀ y ∈ C.pick x, G.Adj x y
  active : C.high ⊆ C.vertices \ C.low
  two : ∀ x ∈ C.high, (C.pick x).card = 2
  targets : C.chosen ⊆ C.low
  triangles : C.triangles ⊆ C.low
  two_low : ∀ y ∈ C.triangles, 2 ≤ degIn G C.low y
  three : ∀ x ∈ C.designated, 3 ≤ degIn G C.triangles x
  base : C.independent ⊆ C.vertices \ C.low
  stable : ∀ x ∈ C.independent, ∀ y ∈ C.independent, ¬ G.Adj x y

def Thin (G : SimpleGraph V) [DecidableRel G.Adj] (y : V) :=
  degIn G (C.vertices \ C.low) y ≤ 1

def Separate := (C.high : Set V).PairwiseDisjoint C.pick

variable {C} (h : C.Shape G) (sep : C.Separate)
include h

private theorem contacts :
    C.pairs ≤ C.independent.card ∧
    5 * C.independent.card ≤ crossing G C.low C.independent + C.pairs := by
  obtain ⟨R,sub,size,localBound⟩ := h.partners
  rw [← size]
  refine ⟨card_le_card sub,?_⟩
  have bound := sum_le_sum localBound
  rw [sum_const,nsmul_eq_mul,mul_comm,sum_add_distrib,← card_filter,
    filter_mem_eq_inter,inter_eq_right.mpr sub] at bound
  exact bound

theorem density [Finite V] :
    C.low.card ≤ C.high.card + C.pairs + C.independent.card + 2 ∧
      (C.high.card + C.pairs + C.independent.card) % 2 = 0 := by
  have bound := h.critical.non_ore_bound h.nonOre
  have split : potential G C.vertices =
      (C.low.card : ℤ) - (C.vertices \ C.low).card := by
    unfold potential
    rw [← sum_sdiff h.lows]
    have one : ∀ v ∈ C.low, (9 - 2 * (degIn G C.vertices v : ℤ)) = 1 :=
      fun v hv => by rw [h.degree v hv]; decide
    have minus : ∀ v ∈ C.vertices \ C.low, (9 - 2 * (degIn G C.vertices v : ℤ)) = -1 :=
      fun v hv => by rw [h.other v hv]; decide
    rw [sum_congr rfl one,sum_congr rfl minus]
    simp [sub_eq_add_neg,add_comm]
  have ds := potential_eq G C.vertices
  have order := card_sdiff_add_card_eq_card h.lows
  rw [split,h.order] at bound ds
  rw [h.order] at order
  omega

private theorem places (pos : 0 < C.independent.card) {U : Finset V} (sub : U ⊆ C.low)
    (free : ∀ y ∈ U, y ∉ C.covered ∨ C.Thin G y) :
    C.chosen.card + 3*C.pairs + U.card + 3*C.independent.card <
      2*C.low.card + C.pairs := by
  classical
  let N := C.low.filter fun y => 0 < degIn G C.independent y
  have ns : N ⊆ C.low := filter_subset ..
  have pay (y) (hy : y ∈ C.low) :
      (if y ∈ C.chosen then 1 else 0) + (if y ∈ N then 1 else 0) +
      (if y ∈ C.triangles then degIn G C.designated y else 0) +
      (if y ∈ U then 1 else 0) ≤ 2 := by
    have a : (if y ∈ C.chosen then 1 else 0) ≤ degIn G C.high y := by
      split
      next m =>
        obtain ⟨x,hx,k⟩ := mem_biUnion.mp m
        exact card_pos.mpr ⟨x,mem_anchors.mpr ⟨hx,(h.sees _ hx _ k).symm⟩⟩
      exact Nat.zero_le _
    have i : (if y ∈ N then 1 else 0) ≤ degIn G C.independent y := by
      split
      next m => exact (mem_filter.mp m).2
      exact Nat.zero_le _
    have total : degIn G (C.vertices \ C.low) y =
        degIn G C.high y + degIn G C.independent y + degIn G C.designated y := by
      rw [← degIn_union h.distinct]
      change _ = degIn G C.group y + degIn G ((C.vertices \ C.low) \ C.group) y
      rw [← degIn_union disjoint_sdiff,group,union_sdiff_of_subset (union_subset h.active h.base)]
    by_cases t : y ∈ U
    · rcases free y t with absent | small
      · simp [covered] at absent
        simp [absent.1,absent.2,t]
        split <;> decide
      unfold Thin at small
      split_ifs at * <;> omega
    by_cases tri : y ∈ C.triangles
    · have v := degIn_union (G := G) (disjoint_sdiff (s := C.low) (t := C.vertices)) y
      rw [union_sdiff_of_subset h.lows,h.degree y hy] at v
      have := h.two_low y tri
      rw [ite_eq_left tri,ite_eq_right t]
      omega
    rw [ite_eq_right tri,ite_eq_right t]
    split_ifs <;> decide
  have sum := sum_le_sum pay
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← card_filter,← card_filter,
    ← sum_filter,← card_filter,filter_mem_eq_inter,filter_mem_eq_inter,filter_mem_eq_inter,
    filter_mem_eq_inter,inter_eq_right.mpr h.targets,inter_eq_right.mpr ns,
    inter_eq_right.mpr h.triangles,inter_eq_right.mpr sub,sum_const,smul_eq_mul] at sum
  have count := sum_le_sum h.three
  rw [sum_const,smul_eq_mul,← crossing, crossing_comm] at count
  have ks := (contacts h).2
  have kernel := h.critical.crossing_strict (ns.trans h.lows) (h.base.trans sdiff_subset)
    (fun _ hv => h.degree _ (ns hv)) (fun _ hv => h.other _ (h.base hv)) (.inr h.stable) (by omega)
  have eq : crossing G N C.independent = crossing G C.low C.independent := by
    apply sum_congr rfl
    intro x hx
    apply le_antisymm (degIn_mono ns x)
    apply card_le_card
    intro y hy
    obtain ⟨k,e⟩ := mem_anchors.mp hy
    exact mem_anchors.mpr ⟨mem_filter.mpr ⟨k,card_pos.mpr ⟨x,mem_anchors.mpr ⟨hx,e.symm⟩⟩⟩,e⟩
  rw [eq] at kernel
  unfold pairs at ks ⊢
  unfold crossing at count
  omega

include sep in
theorem slack [Finite V] {U : Finset V} (sub : U ⊆ C.low)
    (thin : ∀ y ∈ U, C.Thin G y) :
    (C.low \ C.covered).card ≤ 1 ∧ U.card ≤ 2 := by
  have marked : C.chosen.card = C.high.card * 2 := by
    rw [chosen,card_biUnion sep,sum_congr rfl h.two]; simp
  have num := card_sdiff_add_card_eq_card (union_subset h.targets h.triangles)
  change (C.low \ C.covered).card + C.covered.card = _ at num
  have le := card_le_card (show C.chosen ⊆ C.covered from subset_union_left)
  have pos : 0 < C.independent.card := by
    have := h.large
    have := contacts h
    have := density h
    omega
  have count := places h pos (show C.low \ C.covered ⊆ C.low from sdiff_subset)
    (fun _ hy => .inl (mem_sdiff.mp hy).2)
  have extra := places h pos sub (fun _ hy => .inr (thin _ hy))
  have := h.large
  have := contacts h
  have := density h
  omega

#print axioms slack
end Census
end ThreeEdges
