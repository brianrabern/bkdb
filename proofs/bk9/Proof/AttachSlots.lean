import SpecialSlots

/-! # X §§2 and 5. Attach inactive positions to selected or private right vertices -/

namespace BK9.V3.Static
open Finset SimpleGraph Requests
variable {V R L : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A D C J : Finset V} {rows B : R → Finset V} {v x y : V}

theorem attachment_degree (J : Finset V) (target : V → V) (Q : Finset V) :
    (J.filter (fun v => target v ∈ Q)).card = ∑ v ∈ Q, edgeDegree J target v := by
  rw [← sum_card_fiberwise_eq_card_filter]
  rfl

theorem attached_fibre {f : V → R} {target : V → V} {r : R}
    (maps : ∀ v ∈ J, target v ∈ A) (Q : Finset V)
    (sub : ∀ v ∈ A, f v = r → v ∈ Q)
    (bound : Q.card + ∑ v ∈ Q, edgeDegree J target v ≤ 4) [DecidableEq R] :
    edgeDegree A (fun v => if v ∈ J then f (target v) else f v) r ≤ 4 := by
  have cover : (A.filter fun v => (if v ∈ J then f (target v) else f v) = r) ⊆
      Q ∪ J.filter (fun v => target v ∈ Q) := by
    intro v hv
    obtain ⟨va,eq⟩ := mem_filter.mp hv
    split at eq
    · rename_i k
      exact mem_union_right _ (mem_filter.mpr ⟨k,sub _ (maps _ k) eq⟩)
    exact mem_union_left _ (sub v va eq)
  rw [← attachment_degree] at bound
  exact (card_le_card cover).trans ((card_union_le ..).trans bound)

variable [Finite R] [DecidableEq R]

omit [Finite R] in
theorem attached_right (target : V → V) (maps : ∀ v ∈ J, target v ∈ A)
    (small : J.card ≤ 2) (miss : ∀ i, Disjoint (B i) J)
    (cost : ∀ i, (B i).card = 3 ∧ ∑ v ∈ B i, edgeDegree J target v ≤ 1)
    (dis : Pairwise fun i j => Disjoint (B i) (B j))
    (fixed : ∀ v ∈ J, target v ∉ J) :
    ∃ f : V → R ⊕ V, (∀ r, edgeDegree A f r ≤ 4) ∧ (∀ i, ∀ v ∈ B i, f v = .inl i) ∧
      ∀ v ∈ J, f v = f (target v) := by
  obtain ⟨f,_,hit,free⟩ := private_leaves A B (fun i => (cost i).1.le) dis
  let g (v) := if v ∈ J then f (target v) else f v
  refine ⟨g,?_,?_,?_⟩
  · rintro (i | z)
    · apply attached_fibre (f := f) maps (B i)
      · intro v _ eq
        by_cases no : ∀ j, v ∉ B j
        · rw [free _ no] at eq
          contradiction
        push Not at no
        obtain ⟨j,hj⟩ := no
        have eq' := Sum.inl.inj ((hit j v hj).symm.trans eq)
        exact eq' ▸ hj
      have := cost i
      omega
    · apply attached_fibre (f := f) maps {z}
      · intro v _ eq
        by_cases no : ∀ j, v ∉ B j
        · rw [free _ no] at eq
          exact mem_singleton.mpr (Sum.inr.inj eq)
        push Not at no
        obtain ⟨j,hj⟩ := no
        rw [hit j v hj] at eq
        contradiction
      rw [card_singleton,sum_singleton]
      have le : edgeDegree J target z ≤ J.card := card_filter_le ..
      omega
  · intro i v hv
    unfold g
    rw [ite_eq_right (disjoint_left.mp (miss i) hv),hit i v hv]
  · intro v hv
    unfold g
    rw [ite_eq_left hv,ite_eq_right (fixed v hv)]

theorem attached_triples [Finite V] [Finite L] [DecidableEq L]
    (left : V → L) (four : ∀ l, edgeDegree A left l ≤ 4)
    (inside : ∀ r, rows r ⊆ D) (dis : Pairwise fun i j => Disjoint (rows i) (rows j))
    (supply : ∀ r, 6 ≤ crossing G A (rows r))
    (target : V → V) (maps : ∀ v ∈ J, target v ∈ A) (small : J.card ≤ 2)
    (fixed : ∀ v ∈ J, target v ∉ J) (inactive : ∀ v ∈ J, degIn G D v = 0)
    (cap : ∀ v ∈ A, degIn G D v + edgeDegree J target v ≤ 2) :
    ∃ c : V → ℕ, (∀ u ∈ A, c u < 4) ∧
      (∀ u ∈ A, ∀ v ∈ A, c u = c v → left u = left v → u = v) ∧
      (∀ v ∈ J, v ∈ A → c v ≠ c (target v)) ∧
      ∀ r, 3 ≤ ((touching G A (rows r)).image c).card := by
  have budget : ∑ v ∈ A, edgeDegree J target v ≤ 2 := by
    rw [← attachment_degree]
    exact (card_filter_le ..).trans small
  obtain ⟨B,hb,db⟩ := special_slots _ inside dis cap budget supply
  have miss (i) : Disjoint (B i) J := by
    apply Finset.disjoint_left.mpr
    intro v hv k
    obtain ⟨_,w,hw,e⟩ := mem_touching.mp ((hb i).2.1 hv)
    exact (Nat.ne_of_gt (degIn_pos_iff.mpr ⟨w,inside i hw,e⟩)) (inactive v k)
  obtain ⟨f,bound,hit,link⟩ := attached_right target maps small miss
    (fun i => ⟨(hb i).1,(hb i).2.2⟩) db fixed
  obtain ⟨c,col⟩ := bipartite_edge_colouring A left f 4 four bound
  refine ⟨c,col.bound,fun u hu v hv eq k => col.unique u hu v hv eq (.inl k),?_,?_⟩
  · intro v hv va eq
    have same := col.unique v va _ (maps v hv) eq (.inr (link _ hv))
    exact fixed _ hv (same ▸ hv)
  intro r
  have sub := (hb r).2.1
  have incl : B r ⊆ A := sub.trans (filter_subset ..)
  have inj : Set.InjOn c ↑(B r) := fun u hu v hv eq =>
    col.unique _ (incl hu) _ (incl hv) eq (.inr ((hit _ _ hu).trans (hit _ _ hv).symm))
  have := card_le_card (image_subset_image (f := c) sub)
  rwa [card_image_of_injOn inj,(hb r).1] at this

end BK9.V3.Static
