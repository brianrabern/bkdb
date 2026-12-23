import SharedMatching
import ContactSlots

/-! # XI §3. Colouring a private family with one additional shared position -/

namespace BK9.V3.Static
open Finset Requests
variable {V R L : Type*} [DecidableEq V] [DecidableEq R] [DecidableEq L]
variable {E Y : Finset V} {x : V} {B : R → Finset V}

omit [DecidableEq V] [DecidableEq R] in
theorem leaf_preimage {f : V → R ⊕ V}
    (hit : ∀ i, ∀ v ∈ B i, f v = .inl i)
    (free : ∀ v, (∀ i, v ∉ B i) → f v = .inr v) {i : R}
    (eq : f x = .inl i) : x ∈ B i := by
  by_cases no : ∀ j, x ∉ B j
  · rw [free _ no] at eq
    contradiction
  push Not at no
  obtain ⟨j,hj⟩ := no
  exact Sum.inl.inj ((hit _ _ hj).symm.trans eq) ▸ hj

theorem shared_sets [Finite V] [Finite R] [Finite L] (left : V → L)
    (four : ∀ l, edgeDegree E left l ≤ 4) (hx : x ∈ E) (hy : Y ⊆ E) (miss : x ∉ Y)
    (small : Y.card ≤ 2) (sub : ∀ i, B i ⊆ E) (size : ∀ i, (B i).card ≤ 3)
    (dis : Pairwise fun i j => Disjoint (B i) (B j))
    (sparse : ∀ i, x ∈ B i → ∀ l, l ≠ left x → edgeDegree (Y ∪ B i) left l ≤ 3) :
    ∃ c : V → ℕ, (∀ v ∈ E, c v < 4) ∧
      (∀ u ∈ E, ∀ v ∈ E, left u = left v → c u = c v → u = v) ∧
      (∀ i, Set.InjOn c ↑(B i)) ∧ c x = 3 ∧ ∀ y ∈ Y, c y < 3 := by
  obtain ⟨f,three,hit,free⟩ := private_leaves E B size dis
  have single (l) (full : edgeDegree E left l = 4) (other : l ≠ left x) :
      ∃ e ∈ E, left e = l ∧ f e ≠ f x ∧ e ∉ Y := by
    by_contra! no
    by_cases h : ∃ i, x ∈ B i
    · obtain ⟨i,hx⟩ := h
      have le : edgeDegree E left l ≤ edgeDegree (Y ∪ B i) left l := by
        apply card_le_card
        intro e he
        obtain ⟨k,eq⟩ := mem_filter.mp he
        refine mem_filter.mpr ⟨?_,eq⟩
        by_cases ey : e ∈ Y
        · exact mem_union_left _ ey
        have same : f e = f x := by_contra fun ne => ey (no e k eq ne)
        exact mem_union_right _ (leaf_preimage hit free (same.trans (hit i x hx)))
      have := sparse i hx l other
      omega
    push Not at h
    have cover : E.filter (fun e => left e = l) ⊆ Y := by
      intro e he
      obtain ⟨k,eq⟩ := mem_filter.mp he
      apply no e k eq
      intro same
      by_cases used : ∃ i, e ∈ B i
      · obtain ⟨i,hi⟩ := used
        exact h _ (leaf_preimage hit free (same.symm.trans (hit i e hi)))
      push Not at used
      rw [free _ used,free _ h] at same
      exact other (eq.symm.trans (congrArg left (Sum.inr.inj same)))
    have le : edgeDegree E left l ≤ Y.card := card_le_card cover
    omega
  obtain ⟨c,col,cx,avoid⟩ := shared_colouring hx hy miss small single four three
  refine ⟨c,col.bound,fun u hu v hv k eq => col.unique u hu v hv eq (.inl k),?_,cx,avoid⟩
  exact fun i _ hu _ hv eq => col.unique _ (sub i hu) _ (sub i hv) eq
    (.inr ((hit i _ hu).trans (hit i _ hv).symm))

end BK9.V3.Static
