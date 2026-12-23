import Partition.Exceptions

/-! # A353 v2 IV §§2–3. Partial overlap forces three equality releases -/

namespace BK9.V3.Partition

open Finset

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A B H P Q L : Finset V} {x y : V}

/-- Crossing a partial four produces at least three links into one
exterior clique. At most one counted component can absorb a link. -/
theorem partial_charge (psub : P ⊆ L) (p : G.IsNClique 4 P)
    (meet : ¬ Disjoint P Q) (out : ¬ P ⊆ Q) :
    2 ≤ excess G (L \ Q) Q ∧
      ∀ u ∈ P ∩ Q, excess G (L \ Q) (Q.erase u) < excess G (L \ Q) Q := by
  let A := L \ Q
  let X := P ∩ Q
  let Y := P \ Q
  let E := X ×ˢ Y
  obtain ⟨z, zp, zq⟩ := not_disjoint_iff.mp meet
  obtain ⟨w, wp, wq⟩ := not_subset.mp out
  have m := card_pos.mpr (show X.Nonempty from ⟨z,mem_inter.mpr ⟨zp,zq⟩⟩)
  have k := card_pos.mpr (show Y.Nonempty from ⟨w,mem_sdiff.mpr ⟨wp,wq⟩⟩)
  have eq : Y.card + X.card = 4 := (card_sdiff_add_card_inter P Q).trans p.card_eq
  have e3 : 3 ≤ E.card := by
    unfold E
    rw [card_product]
    have : X.card ≤ 3 := by omega
    interval_cases X.card <;> omega
  have sub : Y ⊆ A := fun _ h => mem_sdiff.mpr
    ⟨psub (mem_sdiff.mp h).1, (mem_sdiff.mp h).2⟩
  have all : E ⊆ links G A Q := by
    intro e he
    obtain ⟨u,v⟩ := mem_product.mp he
    obtain ⟨up, uq⟩ := mem_inter.mp u
    obtain ⟨vp, vq⟩ := mem_sdiff.mp v
    exact mem_links.mpr ⟨⟨uq, sub v⟩, p.isClique up vp (fun eq => vq (eq ▸ uq))⟩
  have contains {T : Finset V} (ht : T ∈ touched G A E) : Y ⊆ T := by
    obtain ⟨count, e, he, hit⟩ := mem_touched.mp ht
    have clique : G.IsClique (Y : Set V) := by
      intro a ha b hb ne
      exact p.isClique (mem_sdiff.mp ha).1 (mem_sdiff.mp hb).1 ne
    exact clique_closed (mem_counted.mp count).2.2 sub clique (mem_product.mp he).2 hit
  have cap : (touched G A E).card ≤ 1 := by
    apply card_le_one.mpr
    intro C hc D hd
    have wy : w ∈ Y := mem_sdiff.mpr ⟨wp,wq⟩
    exact counted_unique (mem_touched.mp hc).1 (mem_touched.mp hd).1
      (contains hc wy) (contains hd wy)
  constructor
  · apply le_trans _ (charge_mono G A all)
    unfold charge
    omega
  intro u hu
  apply exceptional_iff.mpr
  have hit : (u,w) ∈ E := mem_product.mpr ⟨hu, mem_sdiff.mpr ⟨wp,wq⟩⟩
  refine ⟨w, all hit, ?_⟩
  rintro ⟨T, count, mem, only⟩
  have inc := contains (mem_touched.mpr ⟨count, (u,w), hit, mem⟩)
  have one : E.card ≤ 1 := by
    apply card_le_one.mpr
    intro e he f hf
    exact (only e (all he) (inc (mem_product.mp he).2)).trans
      (only f (all hf) (inc (mem_product.mp hf).2)).symm
  omega

noncomputable def releases (G : SimpleGraph V) [DecidableRel G.Adj] (L Q : Finset V) : Finset V := by
  classical
  exact Q.filter fun x => cost G L = cost G (L.erase x) + 5

variable [Fintype V]

/-- Every common row is an equality release. Its degree bounds the union
of the four and the five by six vertices. -/
theorem Primary.overlap_three (h : Primary G B H) (hx : Hole B H x)
    (bound : ∀ v, G.degree v ≤ 9) (u : Unique G (insert x B) Q)
    (psub : P ⊆ insert x B) (p : G.IsNClique 4 P)
    (meet : ¬ Disjoint P Q) (out : ¬ P ⊆ Q) :
    cost G (insert x B) = cost G B + 5 ∧
      (P ∩ Q).card = 3 ∧ P ∩ Q ⊆ releases G (insert x B) Q := by
  obtain ⟨high, all⟩ := partial_charge psub p meet out
  have big : cost G (insert x B) = cost G B + 5 := by
    have gain := h.activation_gain hx u.no
    have le := h.hole_upper (bound _) hx
    by_contra bad
    have small := h.ordinary_excess hx u (by omega)
    omega
  have hit : P ∩ Q ⊆ releases G (insert x B) Q := by
    intro z hz
    have zq := (mem_inter.mp hz).2
    exact mem_filter.mpr ⟨zq, (h.nonordinary_iff hx u big zq).mpr (all z hz)⟩
  obtain ⟨z, zp, zq⟩ := not_disjoint_iff.mp meet
  have degree := (h.nonordinary_exchange hx bound u big zq
    (all z (mem_inter.mpr ⟨zp,zq⟩))).2.1
  have sub : (P ∪ Q).erase z ⊆ anchors G (insert x B) z := by
    intro v hv
    obtain ⟨ne, mem⟩ := mem_erase.mp hv
    exact mem_anchors.mpr ⟨union_subset psub u.sub mem,
      (mem_union.mp mem).elim (fun hp => p.isClique zp hp ne.symm)
        (fun hq => u.five.isClique zq hq ne.symm)⟩
  have size := (card_le_card sub).trans degree.le
  rw [card_erase_of_mem (mem_union_left _ zp)] at size
  have count := card_union_add_card_inter P Q
  rw [p.card_eq, u.five.card_eq] at count
  have lt : (P ∩ Q).card < P.card := card_lt_card ((ssubset_iff_of_subset
    inter_subset_left).mpr (by
      obtain ⟨v, hp, hq⟩ := not_subset.mp out
      exact ⟨v, hp, fun hm => hq (mem_inter.mp hm).2⟩))
  rw [p.card_eq] at lt
  exact ⟨big, by omega, hit⟩

theorem Primary.nonoverlap (h : Primary G B H) (hx : Hole B H x)
    (bound : ∀ v, G.degree v ≤ 9) (u : Unique G (insert x B) Q)
    (register : cost G (insert x B) ≤ cost G B + 4 ∨
      (releases G (insert x B) Q).card ≤ 2)
    (psub : P ⊆ B) (p : G.IsNClique 4 P) (meet : ¬ Disjoint P (Q.erase x)) :
    P = Q.erase x := by
  apply eq_of_subset_of_card_le
  · have sub : P ⊆ Q := by
      by_contra out
      obtain ⟨big, size, hit⟩ := h.overlap_three hx bound u
        (psub.trans (subset_insert _ _)) p
        (fun d => meet (d.mono_right (erase_subset _ _))) out
      have := card_le_card hit
      omega
    exact fun y hy => mem_erase.mpr ⟨fun e => hx.1 (e ▸ psub hy), sub hy⟩
  rw [card_erase_of_mem (five_mem h.left u.sub u.five), u.five.card_eq, p.card_eq]

end BK9.V3.Partition
