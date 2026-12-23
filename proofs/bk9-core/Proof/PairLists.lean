import BK9.Critical
import Hyper.Hall

/-!
# Hall argument for A353 v2 I §1

A disjoint pair of lists with sufficiently large total size cannot be present
in a deficient family. An intersecting pair at nonadjacent vertices can use
a repeated colour, costing at most one entry in each remaining list.
-/

open Finset
namespace BK9.V3.Tips
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
  {D : Finset V} {L : V → Finset ℕ} {x y p q : V}

private theorem deficient_lists (bad : ¬ ListCol G D L) :
    ∃ T ⊆ D, ∃ P : Finset ℕ, P.card < T.card ∧ ∀ v ∈ T, L v ⊆ P := by
  by_cases h : ∀ T ⊆ D, T.card ≤ (T.biUnion L).card
  · obtain ⟨c, ok, inj⟩ := Hyper.clique_sdr h
    exact (bad ⟨c, ok, fun _ i _ j e eq => e.ne (inj i j eq)⟩).elim
  push Not at h
  obtain ⟨T, ht, h⟩ := h
  exact ⟨T, ht, _, h, fun _ i => subset_biUnion_of_mem L i⟩

private theorem erase_cost (S : Finset ℕ) (a : ℕ) : S.card ≤ (S.erase a).card + 1 := by
  by_cases h : a ∈ S
  · rw [card_erase_of_mem h]; omega
  · rw [erase_eq_of_notMem h]; omega

private theorem repeat_colour (miss : ¬ G.Adj x y) {a : ℕ} (ax : a ∈ L x) (ay : a ∈ L y)
    (h : ListCol G (D \ {x,y}) (fun v => (L v).erase a)) : ListCol G D L := by
  obtain ⟨c, good, proper⟩ := h
  let P : Finset V := {x,y}
  have ne (v) (i : v ∈ D) (j : v ∉ P) :=
    (mem_erase.mp (good v (mem_sdiff.mpr ⟨i,j⟩))).1
  refine ⟨fun v => if v ∈ P then a else c v, ?_, ?_⟩
  · intro v i
    by_cases j : v ∈ P <;> simp only [j, ite_true, ite_false]
    · rcases mem_insert.mp j with rfl | j
      · exact ax
      · rw [mem_singleton.mp j]; exact ay
    · exact (mem_erase.mp (good v (mem_sdiff.mpr ⟨i,j⟩))).2
  · intro v i w j e
    by_cases k : v ∈ P <;> by_cases l : w ∈ P <;> simp only [k,l,ite_true,ite_false]
    · simp only [P, mem_insert, mem_singleton] at k l
      rcases k with rfl | rfl <;> rcases l with rfl | rfl
      · exact (e.ne rfl).elim
      · exact (miss e).elim
      · exact (miss e.symm).elim
      · exact (e.ne rfl).elim
    · exact (ne _ j l).symm
    · exact ne _ i k
    · exact proper _ (mem_sdiff.mpr ⟨i,k⟩) _ (mem_sdiff.mpr ⟨j,l⟩) e

private theorem one_pair_lists (hx : x ∈ D) (hy : y ∈ D) (xy : x ≠ y)
    (miss : ¬ G.Adj x y) (lo : ∀ v ∈ D, 2 ≤ (L v).card)
    (core : ∀ v ∈ D, v ≠ x → v ≠ y → D.card ≤ (L v).card + 1)
    (sum : D.card ≤ (L x).card + (L y).card) : ListCol G D L := by
  by_contra bad
  by_cases sep : Disjoint (L x) (L y)
  · obtain ⟨T, sub, P, small, incl⟩ := deficient_lists bad
    have cap := card_le_card sub
    have apart : ¬ (x ∈ T ∧ y ∈ T) := by
      rintro ⟨i,j⟩
      have n := card_le_card (union_subset (incl _ i) (incl _ j))
      rw [card_union_of_disjoint sep] at n
      omega
    have lt := card_lt_card (show T ⊂ D from ⟨sub, fun h => apart ⟨h hx, h hy⟩⟩)
    have only : T ⊆ {x,y} := by
      intro v i
      by_contra n
      simp only [mem_insert, mem_singleton, not_or] at n
      have := core v (sub i) n.1 n.2
      have := card_le_card (incl v i)
      omega
    have h := card_le_card only
    rw [card_pair xy] at h
    obtain ⟨v, i⟩ := card_pos.mp (show 0 < T.card by omega)
    have := (lo v (sub i)).trans (card_le_card (incl v i))
    omega
  obtain ⟨a, ax, ay⟩ := not_disjoint_iff.mp sep
  apply bad
  apply repeat_colour miss ax ay
  by_contra fail
  obtain ⟨T, sub, P, small, incl⟩ := deficient_lists fail
  obtain ⟨v, i⟩ := card_pos.mp (show 0 < T.card by omega)
  obtain ⟨j, n⟩ := mem_sdiff.mp (sub i)
  simp only [mem_insert, mem_singleton, not_or] at n
  have h := core v j n.1 n.2
  have e := (erase_cost (L v) a).trans (Nat.add_le_add_right (card_le_card (incl v i)) 1)
  have k := card_le_card sub
  have cnt := card_sdiff_add_card_eq_card (insert_subset hx (singleton_subset_iff.mpr hy))
  rw [card_pair xy] at cnt
  omega

private theorem first_repeat (hx : x ∈ D) (hy : y ∈ D) (xy : x ≠ y)
    (hp : p ∈ D) (hq : q ∈ D) (pq : p ≠ q) (disj : Disjoint ({x,y} : Finset V) {p,q})
    (nxy : ¬ G.Adj x y) (npq : ¬ G.Adj p q) (lo : ∀ v ∈ D, 3 ≤ (L v).card)
    (core : ∀ v ∈ D, v ∉ ({x,y} : Finset V) → v ∉ ({p,q} : Finset V) →
      D.card ≤ (L v).card + 2)
    (sum : D.card ≤ (L p).card + (L q).card) (share : ¬ Disjoint (L x) (L y)) :
    ListCol G D L := by
  obtain ⟨a, ax, ay⟩ := not_disjoint_iff.mp share
  have cnt := card_sdiff_add_card_eq_card (insert_subset hx (singleton_subset_iff.mpr hy))
  rw [card_pair xy] at cnt
  apply repeat_colour nxy ax ay
  refine one_pair_lists (mem_sdiff.mpr ⟨hp,disjoint_right.mp disj (by simp)⟩)
    (mem_sdiff.mpr ⟨hq,disjoint_right.mp disj (by simp)⟩) pq npq ?_ ?_ ?_
  · intro v i
    have := lo v (mem_sdiff.mp i).1
    have := erase_cost (L v) a
    omega
  · intro v i vp vq
    have := core v (mem_sdiff.mp i).1 (mem_sdiff.mp i).2 (by simp [vp,vq])
    have := erase_cost (L v) a
    omega
  · have := erase_cost (L p) a
    have := erase_cost (L q) a
    omega

/-- Two disjoint nonedges, large pair sums and nearly full lists elsewhere
suffice for a list colouring of any graph on D. -/
theorem two_pair_lists (hx : x ∈ D) (hy : y ∈ D) (xy : x ≠ y)
    (hp : p ∈ D) (hq : q ∈ D) (pq : p ≠ q) (disj : Disjoint ({x,y} : Finset V) {p,q})
    (nxy : ¬ G.Adj x y) (npq : ¬ G.Adj p q) (lo : ∀ v ∈ D, 3 ≤ (L v).card)
    (core : ∀ v ∈ D, v ∉ ({x,y} : Finset V) → v ∉ ({p,q} : Finset V) →
      D.card ≤ (L v).card + 2)
    (left : D.card ≤ (L x).card + (L y).card)
    (right : D.card ≤ (L p).card + (L q).card) : ListCol G D L := by
  by_cases a : Disjoint (L x) (L y)
  · by_cases b : Disjoint (L p) (L q)
    · by_contra bad
      obtain ⟨T, sub, P, small, incl⟩ := deficient_lists bad
      have cap := card_le_card sub
      have absent (i j : V) (hi : i ∈ D) (hj : j ∈ D)
          (sep : Disjoint (L i) (L j)) (bound : D.card ≤ (L i).card + (L j).card) :
          ∃ u ∈ ({i,j} : Finset V), u ∈ D ∧ u ∉ T := by
        by_cases t : i ∈ T
        · refine ⟨j, by simp, hj, ?_⟩
          intro r
          have n := card_le_card (union_subset (incl i t) (incl j r))
          rw [card_union_of_disjoint sep] at n
          omega
        exact ⟨i, by simp, hi, t⟩
      obtain ⟨u, u0, ud, ut⟩ := absent _ _ hx hy a left
      obtain ⟨w, w0, wd, wt⟩ := absent _ _ hp hq b right
      have ne := disjoint_iff_ne.mp disj _ u0 _ w0
      have cnt := card_sdiff_add_card_eq_card (insert_subset ud (singleton_subset_iff.mpr wd))
      rw [card_pair ne] at cnt
      have bound := card_le_card (show T ⊆ D \ {u,w} by
        intro v i
        exact mem_sdiff.mpr ⟨sub i, by simp [show v ≠ u from fun e => ut (e ▸ i),
          show v ≠ w from fun e => wt (e ▸ i)]⟩)
      have only : T ⊆ ({x,y} : Finset V) ∪ {p,q} := by
        intro v h
        by_contra i
        rw [mem_union, not_or] at i
        have := core v (sub h) i.1 i.2
        have := card_le_card (incl v h)
        omega
      let E : Finset V := ({x,y} : Finset V) ∪ {p,q}
      have cnt' := card_sdiff_add_card_eq_card (show ({u,w} : Finset V) ⊆ E from
        insert_subset (mem_union_left _ u0) (singleton_subset_iff.mpr (mem_union_right _ w0)))
      have es : E.card = 4 := by
        unfold E
        rw [card_union_of_disjoint disj, card_pair xy, card_pair pq]
      rw [card_pair ne, es] at cnt'
      have n := card_le_card (show T ⊆ E \ {u,w} by
        intro v i
        exact mem_sdiff.mpr ⟨only i, by simp [show v ≠ u from fun e => ut (e ▸ i),
          show v ≠ w from fun e => wt (e ▸ i)]⟩)
      obtain ⟨v, i⟩ := card_pos.mp (show 0 < T.card by omega)
      have := (lo v (sub i)).trans (card_le_card (incl v i))
      omega
    exact first_repeat hp hq pq hx hy xy disj.symm npq nxy lo
      (fun v i j k => core v i k j) left b
  exact first_repeat hx hy xy hp hq pq disj nxy npq lo core right a

end BK9.V3.Tips
