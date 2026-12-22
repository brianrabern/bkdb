import BK9.Interfaces
import Mathlib.Combinatorics.Hall.Basic

/-!
# Extending 8-colourings: the list-colouring tools used in `MuleLemmas`

`Good G c R` says that `c` is a proper 8-colouring of `G[R]`; `seen G c R v` is the set of colours
on the neighbours of `v` in `R`.  The lemmas extend a good colouring to one more vertex, to a set
coloured greedily, and to a clique by Hall's theorem.  `two_cliques` is the counting step of
Cranston–Rabern, Lemmas 3.6, 3.7 and 3.10: if nonadjacent vertices of `D` have disjoint lists, the
lists are larger than the degrees in `D` by at least two and all lie in a set of `|D| + 2` colours,
then `G[D]` is a disjoint union of two cliques.
-/

open Finset

namespace BK9

namespace MuleLists

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- `c` is a proper colouring of `G[R]` with the colours `0, …, 7`. -/
def Good (G : SimpleGraph V) (c : V → ℕ) (R : Finset V) : Prop :=
  (∀ v ∈ R, c v < 8) ∧ ∀ u ∈ R, ∀ v ∈ R, G.Adj u v → c u ≠ c v

/-- The colours on the neighbours of `v` in `R`. -/
def seen (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → ℕ) (R : Finset V) (v : V) : Finset ℕ :=
  (anchors G R v).image c

omit [DecidableEq V] in
theorem mem_seen {c : V → ℕ} {R : Finset V} {v : V} {a : ℕ} :
    a ∈ seen G c R v ↔ ∃ u ∈ R, G.Adj v u ∧ c u = a := by
  simp [seen, and_assoc]

omit [DecidableEq V] in
theorem card_seen_le (c : V → ℕ) (R : Finset V) (v : V) : (seen G c R v).card ≤ degIn G R v :=
  card_image_le

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem Good.mono {c : V → ℕ} {R R' : Finset V} (h : Good G c R) (hs : R' ⊆ R) : Good G c R' :=
  ⟨fun v hv => h.1 v (hs hv), fun u hu v hv => h.2 u (hs hu) v (hs hv)⟩

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem Good.congr {c c' : V → ℕ} {R : Finset V} (h : Good G c R) (he : ∀ v ∈ R, c' v = c v) :
    Good G c' R :=
  ⟨fun v hv => by rw [he v hv]; exact h.1 v hv,
    fun u hu v hv => by rw [he u hu, he v hv]; exact h.2 u hu v hv⟩

/-- Give the new vertex `v` a colour it does not see. -/
theorem extend_one {c : V → ℕ} {R : Finset V} (hc : Good G c R) {v : V} (hv : v ∉ R) {a : ℕ}
    (ha : a < 8) (hs : a ∉ seen G c R v) : Good G (Function.update c v a) (insert v R) := by
  have hne : ∀ u ∈ R, u ≠ v := fun u hu h => hv (h ▸ hu)
  have key : ∀ u ∈ R, G.Adj v u → c u ≠ a := fun u hu h he => hs (mem_seen.mpr ⟨u, hu, h, he⟩)
  refine ⟨?_, ?_⟩
  · intro u hu
    rcases mem_insert.mp hu with rfl | hu
    · simpa using ha
    · rw [Function.update_of_ne (hne u hu)]; exact hc.1 u hu
  · intro u hu w hw huw
    rcases mem_insert.mp hu with h1 | hu' <;> rcases mem_insert.mp hw with h2 | hw'
    · exact absurd (h1.trans h2.symm) huw.ne
    · subst h1
      rw [Function.update_self, Function.update_of_ne (hne w hw')]
      exact (key w hw' huw).symm
    · subst h2
      rw [Function.update_self, Function.update_of_ne (hne u hu')]
      exact key u hu' huw.symm
    · rw [Function.update_of_ne (hne u hu'), Function.update_of_ne (hne w hw')]
      exact hc.2 u hu' w hw' huw

/-- Colour the vertices of `D` one after another: possible if each has at most seven neighbours
in `R ∪ D`. -/
theorem extend_greedy {c : V → ℕ} {R D : Finset V} (hc : Good G c R) (hd : Disjoint D R)
    (h : ∀ v ∈ D, degIn G (R ∪ D) v ≤ 7) :
    ∃ c', (∀ v ∈ R, c' v = c v) ∧ Good G c' (R ∪ D) := by
  induction D using Finset.induction_on with
  | empty => exact ⟨c, fun _ _ => rfl, by simpa using hc⟩
  | insert v D hvD ih =>
    have hsub : R ∪ D ⊆ R ∪ insert v D := union_subset_union_right (subset_insert v D)
    obtain ⟨c', he, hc'⟩ := ih (hd.mono_left (subset_insert v D)) fun u hu =>
      (degIn_mono hsub u).trans (h u (mem_insert_of_mem hu))
    have hvR : v ∉ R := Finset.disjoint_left.mp hd (mem_insert_self v D)
    have hv : v ∉ R ∪ D := fun hm => (mem_union.mp hm).elim hvR hvD
    have h1 := (card_seen_le (G := G) c' (R ∪ D) v).trans
      ((degIn_mono hsub v).trans (h v (mem_insert_self v D)))
    obtain ⟨a, ha, has⟩ := exists_notMem_of_card (L := range 8) (F := seen G c' (R ∪ D) v)
      (by rw [card_range]; omega)
    refine ⟨Function.update c' v a, ?_, ?_⟩
    · intro u hu
      rw [Function.update_of_ne (fun e : u = v => hvR (e ▸ hu))]; exact he u hu
    · rw [union_insert]
      exact extend_one hc' hv (mem_range.mp ha) has

/-- Colour the set `C` with distinct colours, by Hall's theorem. `P` collects colours that are
given up; every vertex of `C` sees at most one colour outside `P`.  The only obstruction is a
colour outside `P` seen by all of `C`. -/
theorem extend_clique {c : V → ℕ} {R C : Finset V} (hc : Good G c R) (hd : Disjoint C R)
    (P : Finset ℕ) (hP : P.card + C.card ≤ 8) (h1 : ∀ v ∈ C, (seen G c R v \ P).card ≤ 1) :
    (∃ c', (∀ v ∈ R, c' v = c v) ∧ Good G c' (R ∪ C)) ∨
      ∃ d, d ∉ P ∧ ∀ v ∈ C, d ∈ seen G c R v := by
  by_cases hno : ∃ d, d ∉ P ∧ ∀ v ∈ C, d ∈ seen G c R v
  · exact Or.inr hno
  left
  push Not at hno
  have hT : C.card ≤ (range 8 \ P).card := by
    have := le_card_sdiff P (range 8)
    rw [card_range] at this
    omega
  have hall : ∀ s : Finset C, s.card ≤ (s.biUnion fun v => range 8 \ seen G c R v.1).card := by
    intro s
    by_cases hs : s.card = C.card
    · have hall : ∀ v ∈ C, ∀ hv : v ∈ C, (⟨v, hv⟩ : C) ∈ s := by
        intro v _ hv
        have : s = univ := by
          rw [← card_eq_iff_eq_univ, hs, Fintype.card_coe]
        rw [this]; exact mem_univ _
      rw [hs]
      refine hT.trans (card_le_card ?_)
      intro d hd
      obtain ⟨v, hv, hvd⟩ := hno d (mem_sdiff.mp hd).2
      exact mem_biUnion.mpr ⟨⟨v, hv⟩, hall v hv hv, mem_sdiff.mpr ⟨(mem_sdiff.mp hd).1, hvd⟩⟩
    · rcases s.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
      · simp
      · have hlt : s.card < C.card := by
          refine lt_of_le_of_ne ?_ hs
          have := card_le_univ s
          rwa [Fintype.card_coe] at this
        have h2 : (range 8 \ P) \ (seen G c R v.1 \ P) ⊆ range 8 \ seen G c R v.1 := by
          intro d hd
          simp only [mem_sdiff, not_and, not_not] at hd ⊢
          exact ⟨hd.1.1, fun h => hd.1.2 (hd.2 h)⟩
        have h3 := le_card_sdiff (seen G c R v.1 \ P) (range 8 \ P)
        have h4 := h1 v.1 v.2
        have h5 := card_le_card h2
        have h6 : (range 8 \ seen G c R v.1).card ≤
            (s.biUnion fun v => range 8 \ seen G c R v.1).card :=
          card_le_card (subset_biUnion_of_mem (fun v : C => range 8 \ seen G c R v.1) hv)
        omega
  obtain ⟨f, hinj, hf⟩ := (all_card_le_biUnion_card_iff_exists_injective _).mp hall
  have hR : ∀ v ∈ R, v ∉ C := fun v hv h => Finset.disjoint_left.mp hd h hv
  have cross : ∀ u (hu : u ∈ C), ∀ v ∈ R, G.Adj u v → f ⟨u, hu⟩ ≠ c v := by
    intro u hu v hv huv he
    exact (mem_sdiff.mp (hf ⟨u, hu⟩)).2 (mem_seen.mpr ⟨v, hv, huv, he.symm⟩)
  refine ⟨fun v => if h : v ∈ C then f ⟨v, h⟩ else c v, ?_, ?_, ?_⟩
  · intro v hv; simp [hR v hv]
  · intro v hv
    by_cases h : v ∈ C
    · simp only [h, dite_true]
      exact mem_range.mp (mem_sdiff.mp (hf ⟨v, h⟩)).1
    · simp only [h, dite_false]
      exact hc.1 v ((mem_union.mp hv).resolve_right h)
  · intro u hu v hv huv
    by_cases h : u ∈ C <;> by_cases h' : v ∈ C <;> simp only [h, h', dite_true, dite_false]
    · exact fun he => huv.ne (congrArg Subtype.val (hinj he))
    · exact cross u h v ((mem_union.mp hv).resolve_right h') huv
    · exact (cross v h' u ((mem_union.mp hu).resolve_right h) huv.symm).symm
    · exact hc.2 u ((mem_union.mp hu).resolve_right h) v ((mem_union.mp hv).resolve_right h') huv

/-- The counting step behind Cranston–Rabern 3.6, 3.7 and 3.10. -/
theorem two_cliques {D : Finset V} {L : V → Finset ℕ} {P : Finset ℕ} (hP : P.card ≤ D.card + 2)
    (hL : ∀ v ∈ D, L v ⊆ P) (hcard : ∀ v ∈ D, degIn G D v + 2 ≤ (L v).card)
    (hdis : ∀ u ∈ D, ∀ v ∈ D, u ≠ v → ¬ G.Adj u v → Disjoint (L u) (L v))
    {u v : V} (hu : u ∈ D) (hv : v ∈ D) (huv : u ≠ v) (hn : ¬ G.Adj u v) :
    degIn G D u + degIn G D v + 2 = D.card ∧ (L u).card + (L v).card ≤ P.card ∧
      ∀ w ∈ D, w ≠ u → w ≠ v → (G.Adj w u ↔ ¬ G.Adj w v) := by
  classical
  have hpair : Indep G {u, v} := by
    intro a ha b hb hab
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact G.loopless.irrefl _ hab
    · exact hn hab
    · exact hn hab.symm
    · exact G.loopless.irrefl _ hab
  obtain ⟨J, hJ, hmax⟩ := (D.powerset.filter fun J => Indep G J ∧ {u, v} ⊆ J).exists_max_image card
    ⟨{u, v}, by
      simp only [mem_filter, mem_powerset]
      exact ⟨insert_subset hu (singleton_subset_iff.mpr hv), hpair, Subset.rfl⟩⟩
  simp only [mem_filter, mem_powerset] at hJ hmax
  obtain ⟨hJD, hJi, hJuv⟩ := hJ
  have hdom : D \ J ⊆ J.biUnion (anchors G D) := by
    intro w hw
    obtain ⟨hwD, hwJ⟩ := mem_sdiff.mp hw
    by_contra hno
    have h1 : ∀ j ∈ J, ¬ G.Adj w j := fun j hj h =>
      hno (mem_biUnion.mpr ⟨j, hj, mem_anchors.mpr ⟨hwD, h.symm⟩⟩)
    have := hmax (insert w J) ⟨insert_subset hwD hJD, hJi.insert_of h1,
      hJuv.trans (subset_insert _ _)⟩
    rw [card_insert_of_notMem hwJ] at this
    omega
  have h1 : D.card - J.card ≤ ∑ j ∈ J, degIn G D j := by
    rw [← card_sdiff_of_subset hJD]
    exact (card_le_card hdom).trans card_biUnion_le
  have h2 : ∑ j ∈ J, (L j).card ≤ P.card := by
    rw [← card_biUnion fun a ha b hb hab => hdis a (hJD ha) b (hJD hb) hab (hJi a ha b hb)]
    exact card_le_card (biUnion_subset.mpr fun j hj => hL j (hJD hj))
  have h3 : ∑ j ∈ J, (degIn G D j + 2) ≤ ∑ j ∈ J, (L j).card :=
    sum_le_sum fun j hj => hcard j (hJD hj)
  rw [sum_add_distrib, sum_const, smul_eq_mul] at h3
  have h4 := card_le_card hJD
  have h5 : ({u, v} : Finset V).card = 2 := card_pair huv
  have hJe : J = {u, v} := (eq_of_subset_of_card_le hJuv (by omega)).symm
  subst hJe
  simp only [sum_pair huv] at h1 h2 h3
  have h6 : D \ {u, v} ⊆ anchors G D u ∪ anchors G D v := by
    intro w hw
    obtain ⟨j, hj, hwj⟩ := mem_biUnion.mp (hdom hw)
    rcases mem_insert.mp hj with e | e
    · rw [e] at hwj; exact mem_union_left _ hwj
    · rw [mem_singleton.mp e] at hwj; exact mem_union_right _ hwj
  have h7 := card_le_card h6
  rw [card_sdiff_of_subset hJD, h5] at h7
  have h8 := card_union_add_card_inter (anchors G D u) (anchors G D v)
  have h9 : (anchors G D u).card = degIn G D u := rfl
  have h10 : (anchors G D v).card = degIn G D v := rfl
  refine ⟨by omega, h2, ?_⟩
  intro w hw hwu hwv
  have h11 : w ∉ anchors G D u ∩ anchors G D v := by
    rw [card_eq_zero.mp (show (anchors G D u ∩ anchors G D v).card = 0 by omega)]
    exact notMem_empty w
  have h12 := h6 (mem_sdiff.mpr ⟨hw, by simp [hwu, hwv]⟩)
  simp only [mem_inter, mem_union, mem_anchors, hw, true_and, G.adj_comm u w, G.adj_comm v w]
    at h11 h12
  tauto

end MuleLists

end BK9
