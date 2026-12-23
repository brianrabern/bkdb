import Partition.Growth

/-! # A353 v2 IV §2. The exact formula at a five -/

namespace BK9.V3.Partition

open Finset

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {A Q L : Finset V} {x : V}

theorem five_rooted (A : Finset V) (q : G.IsNClique 5 Q) : rooted G A Q = ∅ := by
  apply eq_empty_of_forall_notMem
  intro C hc
  obtain ⟨c, sub⟩ := mem_rooted.mp hc
  exact (mem_counted.mp c).2.1.free Q sub q

variable [DecidableRel G.Adj]

theorem clique_deg {k : ℕ} (q : G.IsNClique k Q) (hx : x ∈ Q) :
    degIn G (Q.erase x) x = k - 1 := by
  have eq : anchors G (Q.erase x) x = Q.erase x := by
    refine Subset.antisymm (filter_subset _ _) ?_
    intro y hy
    exact mem_anchors.mpr ⟨hy, q.isClique hx (mem_erase.mp hy).2 (mem_erase.mp hy).1.symm⟩
  unfold degIn
  rw [eq, card_erase_of_mem hx, q.card_eq]

/-- Exterior charge of a set of rows. -/
noncomputable def excess (G : SimpleGraph V) [DecidableRel G.Adj] (A Q : Finset V) :=
  charge G A (links G A Q)

theorem excess_erase (G : SimpleGraph V) [DecidableRel G.Adj] (A Q : Finset V) (x : V) :
    excess G A (Q.erase x) ≤ excess G A Q :=
  link_charge_mono _ _ (erase_subset _ _)

/-- A nonzero charge is detected by deleting at least one of the rows. -/
theorem charge_detected (h : 0 < excess G A Q) :
    ∃ x ∈ Q, excess G A (Q.erase x) < excess G A Q := by
  by_contra! no
  apply h.ne'
  unfold excess
  apply charge_zero.mpr
  intro e he
  have xq := (mem_links.mp he).1.1
  exact single_of_row_equal he (le_antisymm (excess_erase G A Q e.1) (no _ xq))

theorem charge_delete (d : Disjoint Q A) (q : G.IsNClique 5 Q) (hx : x ∈ Q) :
    cost G (Q ∪ A) + max 1 (excess G A (Q.erase x)) =
      cost G (Q.erase x ∪ A) + 4 + excess G A Q := by
  have four : G.IsNClique 4 (Q.erase x) := q.erase_of_mem hx
  have tree : Tree G (Q.erase x) := .node four ⟨Q,q,erase_subset _ _⟩
  have dx := d.mono_left (erase_subset x Q)
  have whole := add_clique_count d q.isClique ⟨x, hx⟩
  rw [five_rooted A q, card_empty] at whole
  have cut := add_clique_count dx four.isClique tree.nonempty
  rw [rooted_card dx four tree] at cut
  have full := charge_eq G A (links G A Q)
  have part := charge_eq G A (links G A (Q.erase x))
  rw [links_card, ← sum_erase_add _ _ hx] at full
  rw [links_card] at part
  have fresh : x ∉ Q.erase x ∪ A :=
    fun h => (mem_union.mp h).elim (notMem_erase _ _) (disjoint_left.mp d hx)
  have edge := edges_insert (G := G) fresh
  rw [← insert_union, insert_erase hx, degIn_union dx, clique_deg q hx] at edge
  unfold cost excess
  split at cut <;> omega

theorem charge_formula (sub : Q ⊆ L) (q : G.IsNClique 5 Q) (hx : x ∈ Q) :
    cost G L + max 1 (excess G (L \ Q) (Q.erase x)) =
      cost G (L.erase x) + 4 + excess G (L \ Q) Q := by
  have d : Disjoint Q (L \ Q) := disjoint_left.mpr fun _ h hh => (mem_sdiff.mp hh).2 h
  have eq := charge_delete d q hx
  have u : Q.erase x ∪ (L \ Q) = L.erase x := by
    ext v
    simp only [mem_union, mem_erase, mem_sdiff]
    grind
  rwa [u, union_sdiff_of_subset sub] at eq

end BK9.V3.Partition
