import SuppressionCensus

/-! # A high matching leaves at most four low edges, including a triangle -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {x y w z : V} {R Q D E : Finset V}
open BK9.V3
variable {J : SimpleGraph V} [DecidableRel J.Adj] {W X Y C T : Finset V}
    {K : Holds V} {u v : V}

variable {A B L U : Finset V} {a c : V} {F : SimpleGraph V} [DecidableRel F.Adj]

variable {H I Z : Finset V}

namespace SparseLows

omit [DecidableRel F.Adj] in
theorem minimal_two [Finite V] (bad : ¬ ColOn F H 2) : ∃ T ⊆ H, Crit F 2 T := by
  classical
  let P := {T : Finset V | T ⊆ H ∧ ¬ ColOn F T 2}
  obtain ⟨T,⟨sub,no⟩,minimal⟩ := P.toFinite.exists_minimal ⟨H,Subset.rfl,bad⟩
  have crit : Crit F 2 T := by
    refine ⟨no,?_⟩
    intro x hx
    by_contra fail
    exact notMem_erase x T (minimal ⟨(erase_subset _ _).trans sub,fail⟩ (erase_subset x T) hx)
  exact ⟨T,sub,crit⟩

theorem two_of_matching [Finite V] (h : ∀ x ∈ H, degIn F H x ≤ 1) : ColOn F H 2 := by
  by_contra bad
  obtain ⟨T,sub,crit⟩ := minimal_two bad
  obtain ⟨x,hx⟩ := crit.nonempty
  exact absurd ((crit.le_degIn hx).trans ((degIn_mono sub x).trans (h x (sub hx)))) (by decide)

theorem angle (e : F.Adj x y) (hx : x ∈ L) (hy : y ∈ L) :
    1 ≤ degIn F L x ∧ 2 ≤ degreeSum F L := by
  have one : 1 ≤ degIn F L x := card_pos.mpr ⟨y,mem_anchors.mpr ⟨hy,e⟩⟩
  have two : 1 ≤ degIn F L y := card_pos.mpr ⟨x,mem_anchors.mpr ⟨hx,e.symm⟩⟩
  have le := sum_le_sum_of_subset (f := degIn F L)
    (show ({x,y} : Finset V) ⊆ L by simp [insert_subset_iff,hx,hy])
  rw [sum_pair e.ne] at le
  exact ⟨one,(Nat.add_le_add one two).trans le⟩

omit [DecidableEq V] in
theorem sum_sub (sub : T ⊆ L) : degreeSum F T ≤ degreeSum F L :=
  (sum_le_sum (s := T) (fun x _ => degIn_mono (G := F) sub x)).trans
    (sum_le_sum_of_subset sub)

theorem triangle [Finite V] (bound : degreeSum F L ≤ 8) (bad : ¬ ColOn F L 2) :
    ∃ T ⊆ L, T.card = 3 ∧ CliqueOn F T := by
  obtain ⟨T,sub,crit⟩ := minimal_two bad
  have le : T.card * 2 ≤ degreeSum F T := by
    simpa [degreeSum] using sum_le_sum (s := T) (fun x hx => crit.le_degIn hx)
  have lim := (sum_sub sub).trans bound
  obtain ⟨x,hx⟩ := crit.nonempty
  let N := anchors F T x
  have ns : N ⊆ T := fun _ h => (mem_anchors.mp h).1
  have big : 2 ≤ N.card := crit.le_degIn hx
  have small : (T \ N).card ≤ 2 := by rw [card_sdiff_of_subset ns]; omega
  have xn : x ∈ T \ N := mem_sdiff.mpr ⟨hx,fun h => (mem_anchors.mp h).2.ne rfl⟩
  have far : ∀ y ∈ T \ N, ¬ F.Adj x y := fun _ h e =>
    (mem_sdiff.mp h).2 (mem_anchors.mpr ⟨(mem_sdiff.mp h).1,e⟩)
  by_cases edge : ∃ u ∈ N, ∃ v ∈ N, F.Adj u v
  · obtain ⟨u,hu,v,hv,uv⟩ := edge
    have xu := (mem_anchors.mp hu).2
    have xv := (mem_anchors.mp hv).2
    refine ⟨{x,u,v},by simp [insert_subset_iff,sub hx,sub (ns hu),sub (ns hv)],
      by simp [xu.ne,xv.ne,uv.ne],extend_clique (extend_clique ?_ ?_) ?_⟩
    · simp [CliqueOn]
    · simpa
    · simp [xu,xv]
  exfalso
  apply crit.1
  refine ⟨fun y => if y ∈ N then 0 else 1,by intros; dsimp; split <;> decide,?_⟩
  intro u hu v hv uv
  dsimp
  split <;> split
  · exact False.elim (edge ⟨u,by assumption,v,by assumption,uv⟩)
  · decide
  · decide
  next un vn =>
    have a := mem_sdiff.mpr (show u ∈ T ∧ u ∉ N from ⟨hu,un⟩)
    have b := mem_sdiff.mpr (show v ∈ T ∧ v ∉ N from ⟨hv,vn⟩)
    have xu : x ≠ u := fun e => far v b (e.symm ▸ uv)
    have xv : x ≠ v := fun e => far u a (e.symm ▸ uv.symm)
    have many := card_le_card (show ({x,u,v} : Finset V) ⊆ T \ N by
      simp [insert_subset_iff,xn,a,b])
    simp [xu,xv,uv.ne] at many
    omega

theorem sparse [Finite V] (crit : CriticalOn F X) (non : ¬ FiveOreOn F X)
    (hi : ∀ v ∈ tops F X, degIn F X v = 5)
    (matchH : ∀ v ∈ tops F X, degIn F (tops F X) v ≤ 1) :
    degreeSum F (lowsOf F X) ≤ 8 := by
  let L := lowsOf F X
  let H := tops F X
  have ls : L ⊆ X := filter_subset _ _
  have lo (v) (hv : v ∈ L) : degIn F X v = 4 := (mem_filter.mp hv).2
  have bound := crit.non_ore_bound non
  have split : potential F X = (L.card : ℤ) - H.card := by
    unfold potential
    rw [← sum_sdiff ls]
    have one : ∀ v ∈ L, (9 - 2 * (degIn F X v : ℤ)) = 1 :=
      fun v hv => by rw [lo v hv]; decide
    have minus : ∀ v ∈ H, (9 - 2 * (degIn F X v : ℤ)) = -1 :=
      fun v hv => by rw [hi v hv]; decide
    rw [sum_congr rfl one,sum_congr rfl minus]
    simp [H,tops,L,sub_eq_add_neg,add_comm]
  have all (v) : degIn F L v + degIn F H v = degIn F X v := by
    rw [← degIn_union (show Disjoint L H from disjoint_sdiff),union_sdiff_of_subset ls]
  have pay : H.card * 4 ≤ crossing F L H := by
    have four : ∀ v ∈ H, 4 ≤ degIn F L v := by
      intro v hv
      have a := all v
      rw [hi _ hv] at a
      have k : degIn F H v ≤ 1 := matchH _ hv
      omega
    simpa [crossing] using sum_le_sum four
  rw [crossing_comm] at pay
  have total : degreeSum F L + crossing F H L = L.card * 4 := by
    unfold degreeSum crossing
    rw [← sum_add_distrib,sum_congr rfl (fun v hv => (all v).trans (lo v hv))]
    simp
  change degreeSum F L ≤ 8
  omega
end SparseLows
end ThreeEdges.Support.Policy
