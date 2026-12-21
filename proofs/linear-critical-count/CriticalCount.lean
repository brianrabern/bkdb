import CriticalCount.Batch
import CriticalCount.Boundary

/-!
# Linearly many critical subgraphs under a maximum-degree bound

Theorem `count_family` proves the bound for any family with no independent
hitting set. Theorem `linear_count` specializes to the family of all induced
vertex-critical sets one colour below the host. The final corollary is the
degree-nine instance.

We maximize the size of a subfamily satisfying a potential inequality.
If its union is proper, colour it with k−1 colours and use one colour
class as the independent set for the next batch. This avoids passing to
a minimal obstructing family and makes each fresh choice independent of
earlier ones.
-/

open Finset
namespace BK9.Linear

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d k : ℕ} {U P Y H : Finset V} {A B F : Finset (Finset V)}

omit [Fintype V] in
private theorem track_fresh (P H Y : Finset V) :
    ((P ∪ H) ∩ Y).card = (P ∩ Y).card + ((H \ P) ∩ Y).card := by
  have hd : Disjoint (P ∩ Y) ((H \ P) ∩ Y) :=
    disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (mem_inter.mp hy).1).2 (mem_inter.mp hx).1
  rw [← card_union_of_disjoint hd]
  congr 1
  ext x
  simp only [mem_inter, mem_union, mem_sdiff]
  tauto

/-- Track the vertices of Y already paid for when adding members
of the batch. Overlaps are charged only once. -/
private theorem add_batch (hdeg : ∀ x, G.degree x ≤ d+2)
    (hd : 4 ≤ d) (hc : ∀ H ∈ B, Crit G d H)
    (hn : ∀ H ∈ B, ∀ x ∈ H, x ∉ U → x ∉ Y → 0 < degIn G (U \ H) x) :
    potential G d (U ∪ covered B) ≤ potential G d U +
      3*weight d*((d+1)*B.card + ((U ∪ covered B) ∩ Y).card) := by
  induction B using Finset.induction_on with
  | empty => simp [covered]
  | @insert H B hH ih =>
    have hprev := ih (fun K hK => hc K (mem_insert_of_mem hK))
      (fun K hK => hn K (mem_insert_of_mem hK))
    let P := U ∪ covered B
    have hus : U ⊆ P := subset_union_left
    have hm : ∀ x ∈ H \ P, x ∉ Y → 0 < degIn G (P \ H) x := by
      intro x hx hxY
      obtain ⟨hxH,hxP⟩ := mem_sdiff.mp hx
      have hp := hn H (mem_insert_self _ _) x hxH (fun h => hxP (hus h)) hxY
      exact hp.trans_le (degIn_mono (sdiff_subset_sdiff hus Subset.rfl) _)
    have hnext := add_member hdeg (hc H (mem_insert_self _ _)) hd hm
    have hu : U ∪ covered (insert H B) = P ∪ H := by
      ext x
      simp only [P,covered,biUnion_insert,id_eq,mem_union]
      tauto
    rw [hu, card_insert_of_notMem hH, track_fresh P H Y]
    change potential G d P ≤ potential G d U + 3*weight d*((d+1)*B.card + (P ∩ Y).card) at hprev
    linarith only [hnext,hprev]

private def allowance (d : ℕ) := 3 * weight d * ((d+1)+2*(d+2))

/-- If the union is proper, a fresh batch strictly increases the family
size while preserving the global potential budget. -/
private theorem extend_family (hd : 4 ≤ d) (hdeg : ∀ x, G.degree x ≤ d+2)
    (host : Crit G (d+1) univ) (hc : ∀ H ∈ F, Crit G d H) (hno : Obstructs G F)
    (ha : A ⊆ F) (hcost : potential G d (covered A) ≤ allowance d * A.card)
    (hu : covered A ≠ univ) :
    ∃ A' ⊆ F, potential G d (covered A') ≤ allowance d * A'.card ∧ A.card < A'.card := by
  obtain ⟨B,hB,hne,hdis,Y,hy,hn⟩ := batch hdeg host hc hno ha hu
  refine ⟨A ∪ B,union_subset ha hB,?_,?_⟩
  · have hab : covered (A ∪ B) = covered A ∪ covered B := by
      ext x
      simp only [mem_covered,mem_union]
      grind
    rw [hab,card_union_of_disjoint hdis]
    have hb := add_batch hdeg hd (fun H h => hc H (hB h)) hn
    have hcard : ((covered A ∪ covered B) ∩ Y).card ≤ 2*(d+2)*B.card :=
      (card_le_card inter_subset_right).trans hy
    have hi := Nat.mul_le_mul_left (3*weight d) hcard
    unfold allowance at *
    linarith only [hcost,hb,hi]
  · rw [card_union_of_disjoint hdis]
    exact Nat.lt_add_of_pos_right (card_pos.mpr hne)

private theorem count_aux (hd : 4 ≤ d) (hdeg : ∀ x, G.degree x ≤ d+2)
    (host : Crit G (d+1) univ) (hc : ∀ H ∈ F, Crit G d H) (hno : Obstructs G F) :
    (d-2)*Fintype.card V ≤ allowance d * F.card := by
  classical
  let good := F.powerset.filter (fun A => potential G d (covered A) ≤ allowance d * A.card)
  have hg : good.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),?_⟩⟩
    simp [covered,potential,boundary]
  obtain ⟨A,hA,hmax⟩ := good.exists_max_image card hg
  obtain ⟨ha,hcost⟩ := mem_filter.mp hA
  have hsub := mem_powerset.mp ha
  have hu : covered A = univ := by
    by_contra hu
    obtain ⟨A',ha',hcost',hlt⟩ := extend_family hd hdeg host hc hno hsub hcost hu
    exact hlt.not_ge (hmax A' (mem_filter.mpr ⟨mem_powerset.mpr ha',hcost'⟩))
  have h := hcost.trans (Nat.mul_le_mul_left _ (card_le_card hsub))
  rw [hu,potential,card_univ] at h
  exact (Nat.le_add_right _ _).trans h

/-- Every family of induced vertex-critical (k−1)-chromatic sets
with no independent hitting set has size at least
(k−4)·n / (3·(3k−1)·((k−4)+k·(k−2))). -/
theorem count_family (hk : 6 ≤ k) (hdeg : ∀ x, G.degree x ≤ k)
    (host : Crit G (k-1) univ) (hc : ∀ H ∈ F, Crit G (k-2) H) (hno : Obstructs G F) :
    (k-4)*Fintype.card V ≤ 3*(3*k-1)*((k-4)+k*(k-2))*F.card := by
  have he : k-2+2 = k := by omega
  have h₁ : k-2+1 = k-1 := by omega
  have h₂ : k-2-2 = k-4 := by omega
  have h₃ : (k-1)+2*k = 3*k-1 := by omega
  have hh := count_aux (d := k-2) (by omega) (by rw [he]; exact hdeg)
    (by rw [h₁]; exact host) hc hno
  unfold allowance weight at hh
  rw [he,h₁,h₂,h₃] at hh
  exact hh.trans_eq (by ring)

open Classical in
/-- All distinct vertex sets inducing vertex-critical (k−1)-chromatic
subgraphs. The ambient k is the host chromatic number. -/
noncomputable def criticalSets (G : SimpleGraph V) (k : ℕ) : Finset (Finset V) :=
  univ.filter (fun H => Crit G (k-2) H)

omit [DecidableRel G.Adj] in
@[simp] theorem mem_criticalSets {H : Finset V} :
    H ∈ criticalSets G k ↔ Crit G (k-2) H := by
  classical
  simp [criticalSets]

omit [DecidableRel G.Adj] in
theorem obstructs_criticalSets (hk : 6 ≤ k) (host : Crit G (k-1) univ) :
    Obstructs G (criticalSets G k) := by
  intro I hi
  have hnc : ¬ ColOn G (univ \ I) (k-2) := by
    intro c
    have h := colOn_succ_of_compl hi c
    rw [show k-2+1 = k-1 by omega] at h
    exact host.1 h
  obtain ⟨H,hH,hc⟩ := exists_crit _ hnc
  exact ⟨H, mem_criticalSets.mpr hc, disjoint_sdiff.mono_right hH⟩

/-- Linear growth for the complete family of induced vertex-critical sets. -/
theorem linear_count (hk : 6 ≤ k) (hdeg : ∀ x, G.degree x ≤ k)
    (host : Crit G (k-1) univ) :
    (k-4)*Fintype.card V ≤ 3*(3*k-1)*((k-4)+k*(k-2))*(criticalSets G k).card :=
  count_family hk hdeg host (fun _ h => mem_criticalSets.mp h) (obstructs_criticalSets hk host)

/-- The degree-nine case counts all induced eight-critical vertex sets,
including eight-cliques. -/
theorem linear_count_nine (hdeg : ∀ x, G.degree x ≤ 9) (host : Crit G 8 univ) :
    5*Fintype.card V ≤ 5304*(criticalSets G 9).card :=
  linear_count (k := 9) (by decide) hdeg host

end BK9.Linear
