import SixClasses

/-! # A353 v2 III §3, anticompleteness of the two wings -/

open Finset
namespace BK9.V3.Tips
open Reverse MuleLemmas

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A B : Finset V} {u v : V} {a : ℕ}

theorem wing_cost (m : Minimum G) (h : G.IsNClique a A) (hu : u ∈ A) (B : Finset V) :
    degIn G (univ \ (A ∪ B)) u + a ≤ 10 := by
  have bound := BK9.F.outer h hu
  have := m.degree_le u
  have := degIn_mono (G := G) (show univ \ (A ∪ B) ⊆ univ \ A from
    sdiff_subset_sdiff (Subset.refl _) subset_union_left) u
  omega

theorem wing_cost_adj (m : Minimum G) (h : G.IsNClique a A) (hu : u ∈ A)
    (hv : v ∈ B \ A) (e : G.Adj u v) : degIn G (univ \ (A ∪ B)) u + a ≤ 9 := by
  have bound := BK9.F.outer h hu
  have := m.degree_le u
  obtain ⟨vb, va⟩ := mem_sdiff.mp hv
  have sub : insert v (univ \ (A ∪ B)) ⊆ univ \ A :=
    insert_subset (mem_sdiff.mpr ⟨mem_univ _, va⟩)
      (sdiff_subset_sdiff (Subset.refl _) subset_union_left)
  have eq := degIn_mono (G := G) sub u
  rw [K6Free.degIn_insert_of_notMem (by simp [vb]), ite_eq_left e] at eq
  omega

/-- An edge across the two wings saves one incidence on each of two
different prescribed pairs. This does not require a nonlarge hypothesis. -/
theorem anticomplete_two (m : Minimum G) (h : G.IsNClique 5 A) (k : G.IsNClique 6 B)
    (two : (A ∩ B).card = 2) (hu : u ∈ A \ B) (hv : v ∈ B \ A) : ¬ G.Adj u v := by
  intro e
  have n := card_union_add_card_inter A B
  rw [h.card_eq, k.card_eq, two] at n
  obtain ⟨q, hq, uq⟩ := miss_cross m h k two.ge (by omega) u hu
  obtain ⟨r, hr, vr⟩ := miss_cross m k h (by rw [inter_comm, two])
    (by rw [union_comm]; omega) v hv
  have ne (i) (hi : i ∈ A \ B) (j) (hj : j ∈ B \ A) : i ≠ j :=
    fun f => (mem_sdiff.mp hi).2 (f.symm ▸ (mem_sdiff.mp hj).1)
  have ur : u ≠ r := fun f => vr (f ▸ e.symm)
  have qv : q ≠ v := fun f => uq (f.symm ▸ e)
  have a : A \ B ⊆ (A ∪ B) \ (A ∩ B) := by intro i; simp; tauto
  have b : B \ A ⊆ (A ∪ B) \ (A ∩ B) := by intro i; simp; tauto
  refine double_repeat m (inter_subset_left.trans subset_union_left) two.ge
    (fun _ i _ j => inter_full h k i (mem_sdiff.mp j).1 (fun f => (mem_sdiff.mp j).2 (f.symm ▸ i)))
    (a hu) (b hq) (a hr) (b hv) uq (fun t => vr t.symm)
    (ne _ hu _ hq) ur (ne _ hu _ hv) (ne _ hr _ hq) qv (ne _ hr _ hv) ?_ ?_
  · have left := wing_cost_adj m h (mem_sdiff.mp hu).1 hv e
    have right := wing_cost m k (mem_sdiff.mp hq).1 A
    rw [union_comm] at right
    unfold Fits
    omega
  · have left := wing_cost m h (mem_sdiff.mp hr).1 B
    have right := wing_cost_adj m k (mem_sdiff.mp hv).1 hu e.symm
    rw [union_comm] at right
    unfold Fits
    omega

/-- A cross edge at intersection three forces a seven inside the display. -/
theorem seven_of_cross_three (m : Minimum G) (h : G.IsNClique 5 A) (k : G.IsNClique 6 B)
    (three : (A ∩ B).card = 3) (hu : u ∈ A \ B) (hv : v ∈ B \ A)
    (e : G.Adj u v) : HasSeven G (A ∪ B) := by
  obtain ⟨ua, ub⟩ := mem_sdiff.mp hu
  obtain ⟨vb, va⟩ := mem_sdiff.mp hv
  have many : 4 ≤ degIn G B u := by
    have lo := le_degIn_of_subset (G := G) (v := u)
      (show insert v (A ∩ B) ⊆ B from insert_subset vb inter_subset_right) (by
        intro t ht
        rcases mem_insert.mp ht with rfl | i
        · exact e
        exact h.isClique ua (mem_inter.mp i).1 (fun f => ub (f.symm ▸ (mem_inter.mp i).2)))
    rw [card_insert_of_notMem (by simp [va]), three] at lo
    exact lo
  by_cases full : ∀ t ∈ B, G.Adj u t
  · exact ⟨_, insert_subset (mem_union_left _ ua) subset_union_right, k.insert full⟩
  push Not at full
  obtain ⟨b, hb, miss⟩ := full
  have ba : b ∉ A := fun i => miss (h.isClique ua i (fun f => ub (f.symm ▸ hb)))
  have near (t) (i : t ∈ B.erase b) : G.Adj u t := by
    obtain ⟨tb, j⟩ := mem_erase.mp i
    exact by_contra fun n => (not_le_of_gt many) (BK9.F.three m k ub j hb tb n miss)
  have five : G.IsNClique 5 (B.erase b) :=
    ⟨fun _ i _ j => k.isClique (mem_erase.mp i).2 (mem_erase.mp j).2,
      by rw [card_erase_of_mem hb, k.card_eq]⟩
  have d : Display G (B.erase b) u b :=
    ⟨fun _ i _ j => five.isClique i j, by rw [five.card_eq]; decide,
      fun f => ub (f.symm ▸ hb), miss, near,
      fun _ i => k.isClique hb (mem_erase.mp i).2 (mem_erase.mp i).1.symm⟩
  have card := card_sdiff_add_card_inter A B
  rw [h.card_eq, three] at card
  obtain ⟨q, hq⟩ := card_pos.mp (show 0 < ((A \ B).erase u).card by
    rw [card_erase_of_mem hu]; omega)
  obtain ⟨qu, i⟩ := mem_erase.mp hq
  obtain ⟨qa, qb⟩ := mem_sdiff.mp i
  have qq : ∀ t ∈ B.erase b, G.Adj q t := by
    by_contra! bad
    obtain ⟨w, hw, n⟩ := bad
    obtain ⟨z, hz⟩ := card_pos.mp (show 0 < (A ∩ B).card by omega)
    have sub : A ∩ B ⊆ B.erase b := fun _ j => mem_erase.mpr
      ⟨fun f => ba (f ▸ (mem_inter.mp j).1), (mem_inter.mp j).2⟩
    have join (t) (j : t ∈ A ∩ B) :=
      h.isClique qa (mem_inter.mp j).1 (fun f => qb (f.symm ▸ (mem_inter.mp j).2))
    have out : q ∈ exterior (B.erase b) u b := by
      simp [exterior, qu, qb, show q ≠ b from fun f => qb (f.symm ▸ hb)]
    have cap := d.partial_contacts m.childMinimal out (sub hz) hw (join z hz).symm
      (fun f => n f.symm)
    have hi := le_degIn_of_subset (G := G) (v := q) (sub.trans (subset_union_left (s₂ := {u,b}))) join
    omega
  have six := five.insert near
  refine ⟨insert q (insert u (B.erase b)), insert_subset (mem_union_left _ qa)
    (insert_subset (mem_union_left _ ua) ((erase_subset ..).trans subset_union_right)), six.insert ?_⟩
  intro t ht
  exact (mem_insert.mp ht).elim (fun f => f.symm ▸ h.isClique qa ua qu) (qq t)

end BK9.V3.Tips
