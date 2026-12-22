import Partition.WingSupport

/-! # A353 v2 V §2. The three forbidden fours at a transfer and shared-edge twins -/

namespace BK9.V3.Partition
open Finset

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {A K R P : Finset V} {x w s t : V}

structure Triangle (G : SimpleGraph V) (A K : Finset V) : Prop where
  five : G.IsNClique 5 A
  six : G.IsNClique 6 K
  three : (A ∩ K).card = 3
  small : ¬ Tips.HasSeven G (A ∪ K)

theorem Double.triangle (d : Double G R P x w s) (m : Reverse.Minimum G)
    (sr : s ∈ R) : Triangle G (insert w R) (insert s (insert x P)) :=
  ⟨d.left.insert d.wr,d.six m,by rw [d.count,ite_eq_left sr],d.no_seven m⟩

/-- For each of the three possible central omissions, no vertex outside
the five sees three of the remaining four. -/
theorem Triangle.no_three (a : Triangle G A K) (m : Reverse.Minimum G)
    (ht : t ∈ A ∩ K) {u : V} (out : u ∉ A) : degIn G (A.erase t) u ≤ 2 := by
  obtain ⟨far,row,_⟩ := Tips.triangle_wings m a.five a.six a.three a.small
  by_cases uk : u ∈ K
  · have sub : anchors G (A.erase t) u ⊆ (A ∩ K).erase t := by
      intro v hv
      obtain ⟨va,e⟩ := mem_anchors.mp hv
      obtain ⟨ne,mem⟩ := mem_erase.mp va
      refine mem_erase.mpr ⟨ne,mem_inter.mpr ⟨mem,?_⟩⟩
      by_contra miss
      exact far v (mem_sdiff.mpr ⟨mem,miss⟩) u (mem_sdiff.mpr ⟨uk,out⟩) e.symm
    exact (card_le_card sub).trans (by rw [card_erase_of_mem ht,a.three])
  have off : u ∈ Tips.off A K := mem_sdiff.mpr ⟨mem_univ _,fun h =>
    (mem_union.mp h).elim out uk⟩
  by_cases adj : ∃ c ∈ A ∩ K, G.Adj c u
  · obtain ⟨c,hc,e⟩ := adj
    have h := degIn_mono (G := G) ((erase_subset t A).trans (subset_union_left (s₂ := K))) u
    rw [degIn,degIn,(row _ hc).2 _ (mem_anchors.mpr ⟨off,e⟩),card_singleton] at h
    exact h.trans (by decide)
  have sub : anchors G (A.erase t) u ⊆ A \ K := fun v hv => by
    obtain ⟨va,e⟩ := mem_anchors.mp hv
    have mem := (mem_erase.mp va).2
    exact mem_sdiff.mpr ⟨mem,fun vk => adj ⟨v,mem_inter.mpr ⟨mem,vk⟩,e.symm⟩⟩
  have n := card_sdiff_add_card_inter A K
  rw [a.five.card_eq,a.three] at n
  exact (card_le_card sub).trans (by omega)

theorem Triangle.only_completion (a : Triangle G A K) (m : Reverse.Minimum G)
    (ht : t ∈ A ∩ K) {u : V} (hit : Completes G (A.erase t) u) : u = t := by
  by_contra ne
  have cap := a.no_three m ht (fun ua => hit.outside (mem_erase.mpr ⟨ne,ua⟩))
  have le : (A.erase t).card ≤ degIn G (A.erase t) u :=
    card_le_card (fun _ hv => mem_anchors.mpr ⟨hv,hit _ hv⟩)
  rw [card_erase_of_mem (mem_inter.mp ht).1,a.five.card_eq] at le
  omega

/-- True twins have the same closed neighbourhood. -/
def Twins (G : SimpleGraph V) (x w : V) : Prop :=
  G.Adj x w ∧ ∀ u, u ≠ x → u ≠ w → (G.Adj x u ↔ G.Adj w u)

theorem shared_twins (m : Reverse.Minimum G)
    (five : G.IsNClique 5 A) (six : G.IsNClique 6 K) (two : (A ∩ K).card = 2)
    (hx : x ∈ A ∩ K) (hw : w ∈ A ∩ K) (ne : x ≠ w) : Twins G x w := by
  obtain ⟨_,z,_,row,_⟩ := Tips.edge_wings m five six two
  refine ⟨five.isClique (mem_inter.mp hx).1 (mem_inter.mp hw).1 ne,?_⟩
  intro u ux uw
  by_cases inside : u ∈ A ∪ K
  · exact iff_of_true (Tips.inter_full five six hx inside ux) (Tips.inter_full five six hw inside uw)
  have off : u ∈ Tips.off A K := mem_sdiff.mpr ⟨mem_univ _,inside⟩
  have eq := (row _ hx).trans (row _ hw).symm
  calc
    G.Adj x u ↔ u ∈ anchors G (Tips.off A K) x := by simp [mem_anchors,off]
    _ ↔ u ∈ anchors G (Tips.off A K) w := by rw [eq]
    _ ↔ G.Adj w u := by simp [mem_anchors,off]

theorem Double.twins (d : Double G R P x w s) (m : Reverse.Minimum G)
    (out : s ∉ R) : Twins G x w := by
  apply shared_twins m (d.left.insert d.wr) (d.six m)
    (by rw [d.count,ite_eq_right out]) _ _ (d.wr _ d.xr).ne.symm
  · simp [d.xr]
  simp [d.wp]

end BK9.V3.Partition
