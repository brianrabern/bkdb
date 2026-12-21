import BK9.Basic

open Finset

namespace BK9

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace CutIdentity

/-! ### Sums of degrees -/

omit [Fintype V] [DecidableEq V] in
theorem sum_comm (S T : Finset V) : ∑ u ∈ S, degIn G T u = ∑ w ∈ T, degIn G S w := by
  unfold degIn anchors
  simp only [card_filter]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun w _ => sum_congr rfl fun u _ => ?_
  simp only [G.adj_comm]

omit [Fintype V] in
theorem degIn_insert {S : Finset V} {a : V} (ha : a ∉ S) (v : V) :
    degIn G (insert a S) v = degIn G S v + (if G.Adj v a then 1 else 0) := by
  unfold degIn anchors
  rw [filter_insert]
  by_cases h : G.Adj v a
  · rw [ite_eq_left h, card_insert_of_notMem (fun t => ha (mem_filter.mp t).1)]
    simp [h]
  · simp [h]

omit [Fintype V] in
/-- Handshake: the degree sum of `G[S]` is even. -/
theorem even_sum (S : Finset V) : Even (∑ v ∈ S, degIn G S v) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have h1 : ∑ v ∈ S, (if G.Adj v a then 1 else 0) = degIn G S a := by
      unfold degIn anchors
      rw [card_filter]
      exact sum_congr rfl fun v _ => by simp only [G.adj_comm]
    rw [sum_insert ha]
    simp only [degIn_insert ha]
    rw [sum_add_distrib, h1]
    simp only [G.loopless.irrefl a, ite_false]
    obtain ⟨m, hm⟩ := ih
    exact ⟨degIn G S a + m, by omega⟩

omit [Fintype V] in
theorem degIn_lt {S : Finset V} {v : V} (hv : v ∈ S) : degIn G S v + 1 ≤ S.card := by
  have h1 : anchors G S v ⊆ S.erase v := fun u hu =>
    mem_erase.mpr ⟨(mem_anchors.mp hu).2.ne', (mem_anchors.mp hu).1⟩
  have h2 := card_le_card h1
  rw [card_erase_of_mem hv] at h2
  have h3 : 0 < S.card := card_pos.mpr ⟨v, hv⟩
  unfold degIn
  omega

end CutIdentity

end BK9
