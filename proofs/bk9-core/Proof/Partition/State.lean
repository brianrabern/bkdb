import Partition.Insertion

/-! # A353 v2 IV §1. The primary objective and the first tie -/

namespace BK9.V3.Partition

open Finset

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {A B H K : Finset V} {x : V}

def Free (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ Q ⊆ S, ¬ G.IsNClique 5 Q

structure Valid (G : SimpleGraph V) (B H : Finset V) : Prop where
  disj : Disjoint B H
  left : Free G B
  right : Free G H

omit [DecidableEq V] in
theorem Free.mono (h : Free G A) (sub : B ⊆ A) : Free G B :=
  fun Q ht => h Q (ht.trans sub)

omit [DecidableEq V] in
theorem Valid.flip (h : Valid G B H) : Valid G H B :=
  ⟨h.disj.symm, h.right, h.left⟩

def Hole (B H : Finset V) (x : V) : Prop := x ∉ B ∧ x ∉ H

omit [DecidableEq V] in
theorem Hole.flip (h : Hole B H x) : Hole H B x := h.symm

variable [Fintype V] [DecidableRel G.Adj]

def holes (B H : Finset V) : Finset V := (B ∪ H)ᶜ

noncomputable def total (G : SimpleGraph V) [DecidableRel G.Adj] (B H : Finset V) :=
  cost G B + cost G H + 5 * (holes B H).card

theorem holes_comm (B H : Finset V) : holes B H = holes H B := by
  unfold holes
  rw [union_comm]

theorem total_comm : total G B H = total G H B := by
  unfold total
  rw [holes_comm, Nat.add_comm (cost G B)]

theorem holes_eq (h : Disjoint B H) :
    (holes B H).card + B.card + H.card = Fintype.card V := by
  have le := card_le_univ (B ∪ H)
  unfold holes
  rw [card_compl, card_union_of_disjoint h]
  rw [card_union_of_disjoint h] at le
  omega

structure Primary (G : SimpleGraph V) [DecidableRel G.Adj] (B H : Finset V) : Prop
    extends Valid G B H where
  optimal : ∀ A K, Valid G A K → total G B H ≤ total G A K

/-- Used only to choose the initial state. -/
structure First (G : SimpleGraph V) [DecidableRel G.Adj] (B H : Finset V) : Prop
    extends Primary G B H where
  fewest : ∀ A K, Primary G A K → (holes B H).card ≤ (holes A K).card

theorem exists_first (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ B H, First G B H := by
  classical
  have empty : Free G ∅ := by
    intro Q sub bad
    have := card_le_card sub
    rw [card_empty, bad.card_eq] at this
    omega
  let states := (univ : Finset (Finset V × Finset V)).filter fun p => Valid G p.1 p.2
  have existsState : states.Nonempty :=
    ⟨(∅, ∅), mem_filter.mpr ⟨mem_univ _, disjoint_empty_left _, empty, empty⟩⟩
  obtain ⟨p, hp, first⟩ := exists_min_image states (fun s => total G s.1 s.2) existsState
  have prim : Primary G p.1 p.2 :=
    ⟨(mem_filter.mp hp).2, fun A K v => first (A,K) (mem_filter.mpr ⟨mem_univ _, v⟩)⟩
  let best := (univ : Finset (Finset V × Finset V)).filter fun q => Primary G q.1 q.2
  have existsBest : best.Nonempty := ⟨p, mem_filter.mpr ⟨mem_univ _, prim⟩⟩
  obtain ⟨q, hq, second⟩ := exists_min_image best (fun s => (holes s.1 s.2).card) existsBest
  exact ⟨q.1, q.2, (mem_filter.mp hq).2,
    fun A K h => second (A,K) (mem_filter.mpr ⟨mem_univ _, h⟩)⟩

theorem Primary.flip (h : Primary G B H) : Primary G H B :=
  ⟨h.toValid.flip, fun A K v => total_comm.le.trans (h.optimal A K v)⟩

theorem First.flip (h : First G B H) : First G H B :=
  ⟨h.toPrimary.flip, fun A K p => by rw [holes_comm]; exact h.fewest A K p⟩

theorem Primary.move (h : Primary G B H) (v : Valid G A K)
    (le : total G A K ≤ total G B H) : Primary G A K :=
  ⟨v, fun C D w => le.trans (h.optimal C D w)⟩

theorem Primary.gain (h : Primary G B H) (hx : Hole B H x)
    (ok : Free G (insert x B)) : cost G B + 5 ≤ cost G (insert x B) := by
  have disj := disjoint_insert_left.mpr ⟨hx.2, h.disj⟩
  have le := h.optimal _ _ ⟨disj, ok, h.right⟩
  have before := holes_eq h.disj
  have after := holes_eq disj
  rw [card_insert_of_notMem hx.1] at after
  unfold total at le
  omega

theorem Primary.fill (h : Primary G B H) (hx : Hole B H x)
    (ok : Free G (insert x B)) (le : cost G (insert x B) ≤ cost G B + 5) :
    Primary G (insert x B) H := by
  have disj := disjoint_insert_left.mpr ⟨hx.2, h.disj⟩
  apply h.move ⟨disj, ok, h.right⟩
  have before := holes_eq h.disj
  have after := holes_eq disj
  rw [card_insert_of_notMem hx.1] at after
  unfold total
  omega

theorem Primary.saving (h : Primary G B H) (hx : x ∈ B) :
    cost G B ≤ cost G (B.erase x) + 5 := by
  have disj := h.disj.mono_left (erase_subset x B)
  have le := h.optimal _ _ ⟨disj, h.left.mono (erase_subset _ _), h.right⟩
  have before := holes_eq h.disj
  have after := holes_eq disj
  have := card_erase_add_one hx
  unfold total at le
  omega

theorem Primary.omit_vertex (h : Primary G B H) (hx : x ∈ B)
    (eq : cost G B = cost G (B.erase x) + 5) : Primary G (B.erase x) H := by
  have disj := h.disj.mono_left (erase_subset x B)
  apply h.move ⟨disj, h.left.mono (erase_subset _ _), h.right⟩
  have before := holes_eq h.disj
  have after := holes_eq disj
  have := card_erase_add_one hx
  unfold total
  omega

end BK9.V3.Partition
