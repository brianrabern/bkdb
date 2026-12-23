import Partition.CaseTwo

/-! # A353 v2 VI §1. Free releases and special rows at a five meeting a six -/

namespace BK9.V3.Partition
open Finset

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {A K Q : Finset V} {x y t : V}

/-- At a two-row or three-row intersection with no seven, no exterior
vertex sees four members of the six. -/
theorem wing_three (m : Reverse.Minimum G) (five : G.IsNClique 5 A)
    (six : G.IsNClique 6 K) (lo : 2 ≤ (A ∩ K).card) (hi : (A ∩ K).card ≤ 3)
    (small : ¬ Tips.HasSeven G (A ∪ K)) (out : x ∉ K) : degIn G K x ≤ 3 := by
  obtain ⟨wings,bound⟩ := wing_bound m five six lo hi small
  by_cases inside : x ∈ A
  · have inc : anchors G K x ⊆ A ∩ K := by
      intro v hv
      obtain ⟨vk,e⟩ := mem_anchors.mp hv
      refine mem_inter.mpr ⟨?_,vk⟩
      by_contra va
      exact wings.apart x (mem_sdiff.mpr ⟨inside,out⟩) v (mem_sdiff.mpr ⟨vk,va⟩) e
    exact (card_le_card inc).trans hi
  by_cases hit : ∃ u ∈ A ∩ K, G.Adj x u
  · obtain ⟨u,hu,adj⟩ := hit
    have off : x ∈ Tips.off A K := mem_sdiff.mpr ⟨mem_univ _,
      fun h => (mem_union.mp h).elim inside out⟩
    exact (degIn_mono subset_union_right x).trans
      (bound u hu x (mem_anchors.mpr ⟨off,adj.symm⟩))
  push Not at hit
  obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp lo
  exact BK9.F.three m six out (mem_inter.mp hu).2 (mem_inter.mp hv).2 ne (hit _ hu) (hit _ hv)

omit [Fintype V] in
theorem permit_of_three (six : G.IsNClique 6 K)
    (few : ∀ v, v ∉ K → degIn G K v ≤ 3)
    (sub : Q ⊆ K) (five : G.IsNClique 5 Q) (hy : y ∈ Q) : Permitted G Q y := by
  intro v out hit
  have inside : v ∈ K := by
    by_contra miss
    have le : (Q.erase y).card ≤ degIn G K v :=
      card_le_card fun _ hv => mem_anchors.mpr ⟨sub (mem_erase.mp hv).2,hit _ hv⟩
    rw [card_erase_of_mem hy,five.card_eq] at le
    have := few _ miss
    omega
  exact six.isClique inside (sub hy) (fun e => out (e.symm ▸ hy))

theorem Triangle.permits (a : Triangle G A K) (m : Reverse.Minimum G)
    (sub : Q ⊆ K) (five : G.IsNClique 5 Q) (hy : y ∈ Q) : Permitted G Q y :=
  permit_of_three a.six
    (fun _ => wing_three m a.five a.six (by rw [a.three]; decide) a.three.le a.small)
    sub five hy

/-- Through a special row, any five must use at least three rows of K. -/
theorem Triangle.intersection (a : Triangle G A K) (m : Reverse.Minimum G)
    (ht : t ∈ A ∩ K) (q : G.IsNClique 5 Q) (tq : t ∈ Q) : 3 ≤ (Q ∩ K).card := by
  obtain ⟨_,rows,_⟩ := Tips.triangle_wings m a.five a.six a.three a.small
  obtain ⟨size,one⟩ := rows _ ht
  have tk := (mem_inter.mp ht).2
  have contact (v : V) (hv : v ∈ Q \ K) : G.Adj t v :=
    q.isClique tq (mem_sdiff.mp hv).1 (fun e => (mem_sdiff.mp hv).2 (e ▸ tk))
  have count := card_sdiff_add_card_inter Q K
  rw [q.card_eq] at count
  by_contra! small
  have n := card_sdiff_add_card_inter A K
  rw [a.five.card_eq,a.three] at n
  obtain ⟨u,hu,out⟩ := exists_mem_notMem_of_card_lt_card
    (show (A \ K).card < (Q \ K).card by omega)
  have uk := (mem_sdiff.mp hu).2
  have ua : u ∉ A := fun h => out (mem_sdiff.mpr ⟨h,uk⟩)
  have off : u ∈ Tips.off A K :=
    mem_sdiff.mpr ⟨mem_univ _,fun h => (mem_union.mp h).elim ua uk⟩
  have eq := one u (mem_anchors.mpr ⟨off,contact u hu⟩)
  have inc : Q \ K ⊆ anchors G (Tips.off A K) t := by
    intro v hv
    obtain ⟨vq,vk⟩ := mem_sdiff.mp hv
    refine mem_anchors.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,?_⟩,contact _ hv⟩
    intro inside
    have va := (mem_union.mp inside).resolve_right vk
    have mem : v ∈ anchors G (A ∪ K) u := mem_anchors.mpr ⟨inside,
      q.isClique (mem_sdiff.mp hu).1 vq (fun e => ua (e.symm ▸ va))⟩
    rw [eq,mem_singleton] at mem
    exact vk (mem.symm ▸ tk)
  have := card_le_card inc
  unfold degIn at size
  omega

end BK9.V3.Partition
