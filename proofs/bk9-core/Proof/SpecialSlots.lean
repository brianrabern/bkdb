import MixedLists

/-! # X §§2 and 5. Choosing triples with at most one attached conflict -/

namespace BK9.V3.Static
open Finset SimpleGraph Requests
variable {V R : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A D C : Finset V} {rows : R → Finset V} {v x y : V}

theorem crossing_split (G : SimpleGraph V) [DecidableRel G.Adj] {J : Finset V} (sub : J ⊆ A) :
    crossing G A C = crossing G (A \ J) C + crossing G J C := by
  rw [crossing_comm,crossing_comm G (A \ J),crossing_comm G J]
  unfold crossing
  exact (sum_sdiff sub).symm

variable [Finite R] [DecidableEq R]

/-- An attachment at z consumes a right slot and an incident edge at z.
At most two such edges exist overall. This holds for both the ordinary
case and the doubled contact of §5. -/
theorem special_slots (cost : V → ℕ) (inside : ∀ r, rows r ⊆ D)
    (dis : Pairwise fun i j => Disjoint (rows i) (rows j))
    (cap : ∀ v ∈ A, degIn G D v + cost v ≤ 2)
    (budget : ∑ v ∈ A, cost v ≤ 2) (supply : ∀ r, 6 ≤ crossing G A (rows r)) :
    ∃ B : R → Finset V, (∀ r, (B r).card = 3 ∧ B r ⊆ touching G A (rows r) ∧
      ∑ v ∈ B r, cost v ≤ 1) ∧ Pairwise fun i j => Disjoint (B i) (B j) := by
  classical
  let J := A.filter (fun v => 0 < cost v)
  have js : J ⊆ A := filter_subset ..
  let T (r : R) := touching G J (rows r)
  let part (r : R) := if h : (T r).Nonempty then {h.choose} else (∅ : Finset V)
  have sub (r) : part r ⊆ T r := by
    unfold part
    split
    · rename_i h; exact singleton_subset_iff.mpr h.choose_spec
    exact empty_subset _
  have small (r) : (part r).card ≤ 1 := by unfold part;split <;> simp
  have hit (r) (z) (hz : z ∈ part r) :
      z ∈ J ∧ cost z = 1 ∧ degIn G D z = 1 := by
    obtain ⟨k,w,hw,e⟩ := mem_touching.mp (sub r hz)
    have := cap _ (js k)
    have := (mem_filter.mp k).2
    have := degIn_pos_iff.mpr ⟨w,inside r hw,e⟩
    exact ⟨k,by omega,by omega⟩
  have apart : Pairwise fun i j => Disjoint (part i) (part j) := by
    intro i j ne
    apply Finset.disjoint_left.mpr
    intro z hi hj
    obtain ⟨_,v,hv,e⟩ := mem_touching.mp (sub i hi)
    obtain ⟨_,w,hw,f⟩ := mem_touching.mp (sub j hj)
    have eq := card_le_one.mp (hit i z hi).2.2.le v (mem_anchors.mpr ⟨inside i hv,e⟩)
      w (mem_anchors.mpr ⟨inside j hw,f⟩)
    exact disjoint_left.mp (dis ne) (eq ▸ hv) hw
  let d (r : R) := 3 - (part r).card
  have ordinary (v) (hv : v ∈ A \ J) : cost v = 0 := by
    obtain ⟨a,no⟩ := mem_sdiff.mp hv
    exact Nat.eq_zero_of_not_pos (fun pos => no (mem_filter.mpr ⟨a,pos⟩))
  have capacity (v) (hv : v ∈ A \ J) : degIn G D v ≤ 2 :=
    (Nat.le_add_right _ _).trans (cap _ (mem_sdiff.mp hv).1)
  have enough (r) : 2 * d r ≤ crossing G (A \ J) (rows r) := by
    have split := crossing_split (C := rows r) G js
    have := supply r
    unfold d
    by_cases active : (T r).Nonempty
    · have eq : (part r).card = 1 := by unfold part;rw [dite_eq_left active,card_singleton]
      have k : crossing G J (rows r) ≤ 2 := by
        rw [crossing_comm]
        refine (sum_le_sum ?_).trans ((sum_le_sum_of_subset js).trans budget)
        intro v hv
        have := cap _ (js hv)
        have := (mem_filter.mp hv).2
        have := degIn_mono (G := G) (inside r) v
        omega
      omega
    have eq : crossing G J (rows r) = 0 := by
      rw [crossing_comm]
      apply sum_eq_zero
      intro z hz
      by_contra! ne
      exact active ⟨z,mem_touching.mpr ⟨hz,degIn_pos_iff.mp (Nat.pos_of_ne_zero ne)⟩⟩
    omega
  obtain ⟨B,hb,db⟩ := select_contacts d inside dis capacity enough
  have bn (r) : B r ⊆ A \ J := (hb r).2.trans (filter_subset ..)
  have pj (r) : part r ⊆ J := (sub r).trans (filter_subset ..)
  have mixed (i j) : Disjoint (B i) (part j) := Finset.disjoint_left.mpr (fun _ h k => (mem_sdiff.mp (bn i h)).2 (pj j k))
  refine ⟨fun r => B r ∪ part r,fun r => ⟨?_,?_,?_⟩,?_⟩
  · rw [card_union_of_disjoint (mixed r r),(hb r).1]
    unfold d
    have := small r
    omega
  · exact union_subset ((hb r).2.trans (filter_subset_filter _ sdiff_subset))
      ((sub r).trans (filter_subset_filter _ js))
  · have zero : ∑ z ∈ B r, cost z = 0 := sum_eq_zero (fun z hz => ordinary z (bn r hz))
    rw [sum_union (mixed r r),zero,zero_add,sum_const_nat (fun z hz => (hit r z hz).2.1),mul_one]
    exact small r
  intro i j ne
  exact disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨db ne,mixed i j⟩,
      disjoint_union_right.mpr ⟨(mixed j i).symm,apart ne⟩⟩

end BK9.V3.Static
