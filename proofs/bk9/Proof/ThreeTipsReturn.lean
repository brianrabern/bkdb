import ThreeTipsClaw

/-! A353 v2 XII §1. The four formed on H meets no five and adds twelve
edges to H minus Y. -/

namespace BK9.V3.Partition.ThreeTips
open Finset

variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj]
  {H B P W Y C Q A : Finset V} {x p u : V}

namespace Display
variable (d : Display G J H B P W Y x)
include d

theorem exact_core (hu : u ∈ P) : degIn G (H \ Y) u = 3 := by
  let F := insert x P
  let E := univ \ (F ∪ Y)
  have sum : (∑ v ∈ F, degIn G E v) + ∑ y ∈ Y, degIn G E y = 22 := by
    rw [← sum_union d.triple.disj]
    exact d.contacts.1
  have cap (v) (hv : v ∈ F) : degIn G E v ≤ 2 := d.triple.core_cap d.min.childMinimal hv
  have bound : (∑ y ∈ Y, degIn G E y) ≤ ∑ _y ∈ Y, 4 :=
    sum_le_sum fun _ h => d.triple.tip_cap d.min.childMinimal h
  rw [sum_const,smul_eq_mul,d.triple.size] at bound
  have eq := (sum_eq_sum_iff_of_le cap).mp (by
    have hi := sum_le_sum cap
    have sz : F.card = 5 := d.triple.core.card_eq
    rw [sum_const,smul_eq_mul,sz] at hi ⊢
    omega) u (mem_insert_of_mem hu)
  have row : anchors G (H \ Y) u = insert x (anchors G E u) := by
    apply Subset.antisymm
    · intro v hv
      obtain ⟨h,e⟩ := mem_anchors.mp hv
      by_cases vx : v = x
      · exact mem_insert.mpr (.inl vx)
      exact mem_insert_of_mem (mem_anchors.mpr
        ⟨mem_sdiff.mpr ⟨mem_univ _,d.exterior h vx⟩,e⟩)
    intro v hv
    rcases mem_insert.mp hv with rfl | k
    · exact mem_anchors.mpr ⟨sdiff_subset_sdiff d.w.sub Subset.rfl d.rest,(d.xp _ hu).symm⟩
    obtain ⟨ve,e⟩ := mem_anchors.mp k
    have no := (mem_sdiff.mp ve).2
    have vh := (d.fill v).resolve_right fun vb => no (mem_union_left _
      (mem_insert_of_mem ((mem_counted.mp d.whole).2.2 _ hu _ vb e)))
    exact mem_anchors.mpr ⟨mem_sdiff.mpr ⟨vh,fun h => no (mem_union_right _ h)⟩,e⟩
  have out : x ∉ anchors G E u := fun h =>
    (mem_sdiff.mp (mem_anchors.mp h).1).2 (mem_union_left _ (mem_insert_self ..))
  unfold degIn at eq ⊢
  rw [row,card_insert_of_notMem out,eq]

theorem return_free (hp : p ∈ P) : Free G (returned H P Y p) := by
  intro Q sub five
  have hit : ¬ Q ⊆ H \ Y := fun k => d.primary.left Q (k.trans sdiff_subset) five
  obtain ⟨u,hu,no⟩ := not_subset.mp hit
  have up := (mem_erase.mp ((mem_union.mp (sub hu)).resolve_right no)).2
  have short : (insert x (P.erase p)).card < Q.card := by
    rw [five.card_eq]
    exact lt_of_le_of_lt (card_insert_le ..) (by rw [card_erase_of_mem hp,d.four.card_eq];decide)
  obtain ⟨v,hv,miss⟩ := exists_mem_notMem_of_card_lt_card short
  simp only [mem_insert,not_or] at miss
  have vy := (mem_union.mp (sub hv)).resolve_left miss.2
  have outer := d.exterior vy miss.1
  have only := card_le_one.mp (show (anchors G (insert x P ∪ Y) v).card ≤ 1 from
    d.contacts.2.2 v vy miss.1)
  have vu : v ≠ u := fun e => no (e ▸ vy)
  have uv : u ∈ anchors G (insert x P ∪ Y) v := mem_anchors.mpr
    ⟨mem_union_left _ (mem_insert_of_mem up),five.isClique hv hu vu⟩
  have inc : Q.erase u ⊆ anchors G (univ \ (insert x P ∪ Y)) u := by
    intro z hz
    obtain ⟨zu,zq⟩ := mem_erase.mp hz
    refine mem_anchors.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,?_⟩,five.isClique hu zq zu.symm⟩
    intro k
    have vz : v ≠ z := fun e => outer (e.symm ▸ k)
    exact zu (only z (mem_anchors.mpr ⟨k,five.isClique hv zq vz⟩) _ uv)
  have le := (card_le_card inc).trans
    (d.triple.core_cap d.min.childMinimal (mem_insert_of_mem up))
  rw [card_erase_of_mem hu,five.card_eq] at le
  contradiction

theorem return_edges (hp : p ∈ P) :
    edges G (returned H P Y p) + crossing G H Y = edges G H + 12 := by
  have tri : G.IsNClique 3 (P.erase p) := d.four.erase_of_mem hp
  have num : incidences G Y = 2 * 0 := sum_eq_zero fun _ h => zero_deg (d.triple.indep _ h)
  have yH := d.tips.trans d.w.sub
  have old := add_edges (A := H \ Y) disjoint_sdiff num
  rw [union_sdiff_of_subset yH] at old
  have same : crossing G H Y = crossing G (H \ Y) Y := by
    apply sum_congr rfl
    intro y hy
    have k := degIn_union (G := G) (show Disjoint Y (H \ Y) from disjoint_sdiff) y
    rw [union_sdiff_of_subset yH,zero_deg (d.triple.indep _ hy),zero_add] at k
    exact k
  have dis : Disjoint (P.erase p) (H \ Y) :=
    d.primary.disj.symm.mono ((erase_subset ..).trans d.sub) sdiff_subset
  have eq : crossing G (H \ Y) (P.erase p) = 9 := by
    rw [crossing,sum_const_nat (m := 3) (fun _ h => d.exact_core (mem_erase.mp h).2),tri.card_eq]
  rw [returned,add_edges dis (k := 3) (clique_incidences tri),eq,same]
  omega

end Display
end BK9.V3.Partition.ThreeTips
