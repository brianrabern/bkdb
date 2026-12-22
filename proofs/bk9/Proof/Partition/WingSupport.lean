import Partition.Paired

/-! # A353 v2 V §2. Exact support of a four meeting a shared row -/

namespace BK9.V3.Partition
open Finset

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {A K Q R P : Finset V} {x w s : V}

/-- The edge and triangle cases give different exterior degree bounds.
In both, any exterior vertex seeing the centre sees at most three display rows. -/
theorem wing_bound (m : Reverse.Minimum G)
    (five : G.IsNClique 5 A) (six : G.IsNClique 6 K)
    (lo : 2 ≤ (A ∩ K).card) (hi : (A ∩ K).card ≤ 3)
    (small : ¬ Tips.HasSeven G (A ∪ K)) :
    Tips.Wings G A K ∧ ∀ t ∈ A ∩ K, ∀ z ∈ anchors G (Tips.off A K) t,
      degIn G (A ∪ K) z ≤ 3 := by
  by_cases two : (A ∩ K).card = 2
  · obtain ⟨far,z,_,row,bound⟩ := Tips.edge_wings m five six two
    refine ⟨⟨five,six,lo,hi,far⟩,?_⟩
    intro t ht u hu
    rw [row t ht,mem_singleton] at hu
    subst u
    have eq : A ∪ K = Tips.wing A K ∪ (A ∩ K) :=
      (sdiff_union_of_subset (inter_subset_left.trans subset_union_left)).symm
    have dis : Disjoint (Tips.wing A K) (A ∩ K) := sdiff_disjoint
    rw [eq,degIn_union dis]
    have h : degIn G (A ∩ K) z ≤ (A ∩ K).card := card_le_card (filter_subset _ _)
    omega
  have three : (A ∩ K).card = 3 := by omega
  obtain ⟨far,row,_⟩ := Tips.triangle_wings m five six three small
  refine ⟨⟨five,six,lo,hi,far⟩,?_⟩
  intro t ht u hu
  rw [degIn,(row t ht).2 u hu,card_singleton]
  decide

/-- The four lies in one wing together with its shared rows. All of
that clique, and only that clique, lies in the support. -/
theorem wing_support {n : ℕ} (q : Q.card = 4)
    (one : G.IsNClique n A) (sub : Q ⊆ A) (cross : ¬ Disjoint Q K)
    (far : ∀ u ∈ A \ K, ∀ v ∈ K \ A, ¬ G.Adj u v)
    (hi : (A ∩ K).card ≤ 3)
    (bound : ∀ t ∈ A ∩ K, ∀ z ∈ anchors G (Tips.off A K) t, degIn G (A ∪ K) z ≤ 3) :
    support G Q = (A : Set V) := by
  ext u
  change (u ∈ Q ∨ Completes G Q u) ↔ u ∈ A
  refine ⟨?_,fun hu => or_iff_not_imp_left.mpr fun out v hv =>
    one.isClique hu (sub hv) (fun e => out (e.symm ▸ hv))⟩
  rintro (uq | cu)
  · exact sub uq
  by_contra out
  by_cases uk : u ∈ K
  · have inc : Q ⊆ A ∩ K := fun v hv =>
      mem_inter.mpr ⟨sub hv,by
        by_contra vk
        exact far _ (mem_sdiff.mpr ⟨sub hv,vk⟩) _ (mem_sdiff.mpr ⟨uk,out⟩) (cu _ hv).symm⟩
    have := card_le_card inc
    omega
  obtain ⟨t,tq,tk⟩ := not_disjoint_iff.mp cross
  have outer : u ∈ Tips.off A K := mem_sdiff.mpr ⟨mem_univ _,
    fun h => (mem_union.mp h).elim out uk⟩
  have le := bound t (mem_inter.mpr ⟨sub tq,tk⟩) u (mem_anchors.mpr ⟨outer,(cu _ tq).symm⟩)
  have cap : Q.card ≤ degIn G (A ∪ K) u := card_le_card (fun _ hv =>
    mem_anchors.mpr ⟨mem_union_left _ (sub hv), cu _ hv⟩)
  omega

omit [Fintype V] [DecidableRel G.Adj] in
theorem Double.count (d : Double G R P x w s) :
    (insert w R ∩ insert s (insert x P)).card = if s ∈ R then 3 else 2 := by
  rw [d.inter]
  have wx := (d.wr _ d.xr).ne
  have ws := (d.sp _ d.wp).ne.symm
  split
  · rw [card_insert_of_notMem (by simp [wx,ws]),card_pair d.diff.symm]
  exact card_pair wx

theorem Double.supports (d : Double G R P x w s) (m : Reverse.Minimum G) :
    support G R = (↑(insert w R) : Set V) ∧
    support G P = (↑(insert s (insert x P)) : Set V) := by
  have f := d.left.insert d.wr
  have k := d.six m
  have n := d.count
  obtain ⟨wings,bound⟩ := wing_bound m f k (by split at n <;> omega)
    (by split at n <;> omega) (d.no_seven m)
  refine ⟨wing_support d.left.card_eq f (subset_insert _ _)
    (not_disjoint_iff.mpr ⟨x,d.xr,by simp⟩) wings.apart wings.high bound, ?_⟩
  apply wing_support (K := insert w R) d.right.card_eq k
    ((subset_insert _ _).trans (subset_insert _ _)) (not_disjoint_iff.mpr ⟨w,d.wp,by simp⟩)
  · exact fun u hu v hv e => wings.apart v hv u hu e.symm
  · rw [inter_comm]; exact wings.high
  rw [inter_comm,Tips.off,union_comm]
  exact bound

theorem Double.unique_left (d : Double G R P x w s) (m : Reverse.Minimum G)
    {u : V} (hit : Completes G R u) : u = w := by
  have mem : u ∈ support G R := Or.inr hit
  rw [(d.supports m).1] at mem
  exact (mem_insert.mp mem).resolve_right hit.outside

theorem Double.exact_right (d : Double G R P x w s) (m : Reverse.Minimum G)
    {u : V} (hit : Completes G P u) : u = x ∨ u = s := by
  have mem : u ∈ support G P := Or.inr hit
  rw [(d.supports m).2] at mem
  rcases mem_insert.mp mem with eq | rest
  · exact Or.inr eq
  exact Or.inl ((mem_insert.mp rest).resolve_right hit.outside)

end BK9.V3.Partition
