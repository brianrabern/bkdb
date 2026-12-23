import Partition.Trees

/-! # A353 v2 IV §1. Counted components created or lost by an insertion -/

namespace BK9.V3.Partition

open Finset

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {A B S : Finset V} {x : V}

noncomputable def born (G : SimpleGraph V) (S : Finset V) (x : V) :=
  counted G (insert x S) \ counted G S

noncomputable def lost (G : SimpleGraph V) (S : Finset V) (x : V) :=
  counted G S \ counted G (insert x S)

theorem born_mem (h : A ∈ born G S x) : x ∈ A := by
  obtain ⟨new, no⟩ := mem_sdiff.mp h
  obtain ⟨sub, tree, closed⟩ := mem_counted.mp new
  by_contra out
  apply no
  refine mem_counted.mpr ⟨?_, tree, fun u hu v hv => closed u hu v (mem_insert_of_mem hv)⟩
  intro v hv
  exact (mem_insert.mp (sub hv)).resolve_left (fun eq => out (eq ▸ hv))

theorem born_le_one : (born G S x).card ≤ 1 := by
  apply card_le_one.mpr
  exact fun _ ha _ hb => counted_unique (mem_sdiff.mp ha).1 (mem_sdiff.mp hb).1
    (born_mem ha) (born_mem hb)

theorem balance (G : SimpleGraph V) (S : Finset V) (x : V) :
    (counted G (insert x S)).card + (lost G S x).card =
    (counted G S).card + (born G S x).card := by
  have h := card_sdiff_add_card_inter (counted G S) (counted G (insert x S))
  have k := card_sdiff_add_card_inter (counted G (insert x S)) (counted G S)
  rw [inter_comm] at k
  unfold lost born
  omega

variable [DecidableRel G.Adj]

/-- Distinct incident edges outside the new four consume distinct old trees. -/
theorem exits_le_lost (fresh : x ∉ S) (h : A ∈ born G S x) :
    degIn G S x ≤ 3 + (lost G S x).card := by
  obtain ⟨sub, tree, cl⟩ := mem_counted.mp (mem_sdiff.mp h).1
  have hx := born_mem h
  obtain ⟨Q, _, four, xq, branches⟩ := tree.root hx
  have out (y : V) (hy : y ∈ anchors G S x \ Q) :
      ∃ T ∈ lost G S x, y ∈ T ∧ ∀ z ∈ T, G.Adj x z → z = y := by
    obtain ⟨hit, miss⟩ := mem_sdiff.mp hy
    obtain ⟨ys, e⟩ := mem_anchors.mp hit
    exact (branches y (cl x hx y (mem_insert_of_mem ys) e) miss e).lost fresh cl sub e
  choose! T mem hit only using out
  have le : (anchors G S x \ Q).card ≤ (lost G S x).card := by
    apply card_le_card_of_injOn T (fun _ h => mem _ h)
    intro y hy z hz eq
    exact only z hz y (eq ▸ hit y hy) (mem_anchors.mp (mem_sdiff.mp hy).1).2
  have inside : anchors G S x ∩ Q ⊆ Q.erase x := by
    intro v hv
    obtain ⟨hit, vq⟩ := mem_inter.mp hv
    exact mem_erase.mpr ⟨(mem_anchors.mp hit).2.ne.symm, vq⟩
  have k := card_le_card inside
  rw [card_erase_of_mem xq, four.card_eq] at k
  have := card_sdiff_add_card_inter (anchors G S x) Q
  unfold degIn
  omega

/-- Twice the number of induced edges, counted by incidences. -/
def incidences (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :=
  ∑ v ∈ S, degIn G S v

theorem incidence_insert (fresh : x ∉ S) :
    incidences G (insert x S) = incidences G S + 2 * degIn G S x := by
  have atx : degIn G (insert x S) x = degIn G S x := by
    simp [degIn, anchors, filter_insert]
  have term (v : V) : degIn G (insert x S) v =
      degIn G S v + if G.Adj x v then 1 else 0 := by
    by_cases a : G.Adj x v
    · simp [degIn, anchors, filter_insert, a, a.symm, fresh]
    have b : ¬ G.Adj v x := fun h => a h.symm
    simp [degIn, anchors, filter_insert, a, b]
  unfold incidences
  rw [sum_insert fresh, atx]
  have eq : (∑ v ∈ S, degIn G (insert x S) v) = incidences G S + degIn G S x := by
    simp_rw [term]
    rw [sum_add_distrib, ← sum_filter]
    simp [incidences, degIn, anchors]
  rw [eq]
  unfold incidences
  omega

def edges (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :=
  incidences G S / 2

theorem edges_insert (fresh : x ∉ S) :
    edges G (insert x S) = edges G S + degIn G S x := by
  unfold edges
  rw [incidence_insert fresh]
  omega

noncomputable def cost (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :=
  edges G S + (counted G S).card

/-- An insertion costs at most four at degree at most four. At degree five
the same bound holds if any tree was created or lost. -/
theorem insertion_bound (fresh : x ∉ S) :
    cost G (insert x S) ≤ cost G S + 4 ∨
      (born G S x = ∅ ∧ cost G (insert x S) + (lost G S x).card = cost G S + degIn G S x) := by
  unfold cost
  rw [edges_insert fresh]
  have eq := balance G S x
  rcases (born G S x).eq_empty_or_nonempty with no | ⟨A, ha⟩
  · rw [no, card_empty] at eq
    exact Or.inr ⟨no, by omega⟩
  have le := exits_le_lost fresh ha
  have cap : (born G S x).card ≤ 1 := born_le_one
  exact Or.inl (by omega)

end BK9.V3.Partition
