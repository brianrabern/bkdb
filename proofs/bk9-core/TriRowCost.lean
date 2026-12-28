import TriFourRows

/-! Degree sum on the auxiliary graph. The density theorem is an explicit input. -/
namespace Reopen.Door.Clear.Tri.Signed
open SimpleGraph Finset Function BK9 BK9.GallaiForest
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q R U A B : Finset V} {x y z u v i j k r : V} {L : V → Finset ℕ} {w : V → ℤ}

open LowEdge
variable {D E S : Finset V} {f g h : V → ℕ} {a b c d w : V}

/-- Kostochka and Yancey, arXiv:1209.1173, Theorem 4, in degree-sum
form. A vertex-minimal obstruction contains a spanning critical subgraph. -/
def DensityFour (G : SimpleGraph V) [DecidableRel G.Adj] :=
  ∀ S : Finset V, Crit G 3 S → 10 * #S ≤ 3 * (∑ x ∈ S, degIn G S x) + 4

variable {X Y : Finset V} {T : Finset (Finset V)}

omit [Fintype V] [DecidableEq V] in
theorem reverseSum (G : SimpleGraph V) [DecidableRel G.Adj] (D Y : Finset V) :
    (∑ x ∈ D, degIn G Y x) = ∑ y ∈ Y, degIn G D y := by
  simp only [degIn,anchors,card_filter]
  rw [sum_comm]
  simp only [adj_comm]

theorem portBound (T : Triple G Q) (low : ∀ y ∈ Y, y ∉ highs G)
    (x) (m : x ∈ Q) : degIn G Y x ≤ 3 := by
  rw [← T.outside m]
  exact card_le_card fun _ h => mem_sdiff.mpr
    ⟨(mem_neighborFinset ..).mpr (mem_anchors.mp h).2,fun a =>
       low _ (mem_anchors.mp h).1 (highSub T a)⟩

theorem oneTriangle (P : Triple G Q) (hi : D ⊆ highs G)
    (low : ∀ y ∈ Y, y ∉ highs G)
    (hit : (Q ∩ D).Nonempty) (bound : (∑ x ∈ Q, degIn G Y x) ≤ 4) :
    9 * (∑ x ∈ Q ∩ D, degIn G D x) + 8 * (∑ x ∈ Q ∩ D, degIn G Y x) + 4 ≤
      30 * #(Q ∩ D) := by
  have eq (x) (m : x ∈ Q ∩ D) : degIn G D x = #(Q ∩ D) - 1 := by
    have l := (mem_inter.mp m).1
    have same : anchors G D x = (Q ∩ D).erase x := by
      ext y
      simp only [mem_anchors,mem_erase,mem_inter]
      exact ⟨fun h => ⟨h.2.ne.symm,P.closed _ l _ (mem_filter.mp (hi h.1)).2 h.2,h.1⟩,
        fun h => ⟨h.2.2,P.clique l h.2.1 h.1.symm⟩⟩
    rw [degIn,same,card_erase_of_mem m]
  have u := (sum_le_sum_of_subset (f := degIn G Y) (inter_subset_left (s₁ := Q) (s₂ := D))).trans bound
  have t := sum_le_sum (s := Q ∩ D) fun x m => portBound P low x (mem_inter.mp m).1
  have n := card_pos.mpr hit
  have s := card_le_card (inter_subset_left (s₁ := Q) (s₂ := D))
  rw [P.size] at s
  rw [sum_congr rfl eq,sum_const,smul_eq_mul]
  rw [sum_const,smul_eq_mul] at t
  interval_cases #(Q ∩ D) <;> omega

theorem rowBound (hi : D ⊆ highs G) (low : ∀ y ∈ Y, y ∉ highs G)
    (ts : ∀ Q ∈ T, Triple G Q) (hit : ∀ Q ∈ T, (Q ∩ D).Nonempty)
    (cover : D ⊆ T.biUnion id)
    (bound : ∀ Q ∈ T, (∑ x ∈ Q, degIn G Y x) ≤ 4) :
    9 * (∑ x ∈ D, degIn G D x) + 8 * (∑ x ∈ D, degIn G Y x) + #T * 4 ≤ 30 * #D ∧
    (∑ x ∈ D, degIn G Y x) ≤ #T * 4 := by
  let W := fun Q => Q ∩ D
  have dis : (↑T : Set (Finset V)).PairwiseDisjoint W := by
    intro A m B l ne
    exact Finset.disjoint_left.mpr fun _ i j =>
      ne ((ts _ m).same (ts _ l) (mem_inter.mp i).1 (mem_inter.mp j).1)
  have eq : T.biUnion W = D := by
    apply Subset.antisymm
    · intro x k
      obtain ⟨_,_,l⟩ := mem_biUnion.mp k
      exact (mem_inter.mp l).2
    intro x m
    obtain ⟨Q,l,i⟩ := mem_biUnion.mp (cover m)
    exact mem_biUnion.mpr ⟨Q,l,mem_inter.mpr ⟨i,m⟩⟩
  have k := sum_le_sum fun Q m => oneTriangle (ts Q m) hi low (hit Q m) (bound Q m)
  have e (f : V → ℕ) : (∑ Q ∈ T, ∑ x ∈ Q ∩ D, f x) = ∑ x ∈ D, f x :=
    (sum_biUnion dis).symm.trans (by rw [eq])
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,e,e,
    sum_const,smul_eq_mul,← card_biUnion dis,eq] at k
  refine ⟨k,?_⟩
  rw [← e]
  simpa only [sum_const,smul_eq_mul] using
    (sum_le_sum fun Q m => (sum_le_sum_of_subset (f := degIn G Y)
      (inter_subset_left (s₁ := Q) (s₂ := D))).trans (bound Q m))


theorem sparseAux (cov : ∀ x, G.degree x = 5 → ∃ Q, x ∈ Q ∧ Triple G Q) (sub : S ⊆ highs G ∪ X) (K : Crit G 3 S)
    (low : ∀ y ∈ X, y ∉ highs G)
    (three : ∀ y ∈ X, degIn G (highs G) y = 3)
    (ind : ∀ x ∈ X, ∀ y ∈ X, ¬G.Adj x y)
    (single : ∀ Q, Triple G Q → ∀ x ∈ X, Single G Q x)
    (bound : ∀ Q, Triple G Q → (∑ x ∈ Q, degIn G X x) ≤ 4) :
    3 * (∑ x ∈ S, degIn G S x) + 4 < 10 * #S := by
  let D := S ∩ highs G
  let Y := S ∩ X
  let T := univ.filter fun Q => Triple G Q ∧ (Q ∩ D).Nonempty
  have h : D ⊆ highs G := inter_subset_right
  have y : Y ⊆ X := inter_subset_right
  have sep : Disjoint D Y := Finset.disjoint_left.mpr fun _ i l => low _ (y l) (h i)
  have eq : S = D ∪ Y := by
    unfold D Y
    rw [← inter_union_distrib_left,inter_eq_left.mpr sub]
  have ts (Q) (m : Q ∈ T) := (mem_filter.mp m).2.1
  have cover : D ⊆ T.biUnion id := by
    intro x l
    obtain ⟨Q,i,A⟩ := cov x (mem_filter.mp (h l)).2
    exact mem_biUnion.mpr ⟨Q,mem_filter.mpr ⟨mem_univ _,A,x,mem_inter.mpr ⟨i,l⟩⟩,i⟩
  obtain ⟨price,num⟩ := rowBound h (fun _ l => low _ (y l)) ts
    (fun _ l => (mem_filter.mp l).2.2) cover (fun Q l =>
      (sum_le_sum fun _ _ => degIn_mono y _).trans (bound _ (ts _ l)))
  have none (x) (l : x ∈ Y) : degIn G Y x = 0 := by
    apply card_eq_zero.mpr
    exact eq_empty_iff_forall_notMem.mpr fun z m =>
      ind _ (y l) _ (y (mem_anchors.mp m).1) (mem_anchors.mp m).2
  have tr (x) (l : x ∈ Y) : degIn G D x = 3 := by
    have a := K.le_degIn (mem_inter.mp l).1
    rw [eq,degIn_union sep,none _ l,add_zero] at a
    exact le_antisymm ((degIn_mono h x).trans_eq (three _ (y l))) a
  have pairs : (∑ x ∈ D, degIn G Y x) = #Y * 3 := by
    rw [reverseSum,sum_congr rfl tr,sum_const,smul_eq_mul]
  have total : (∑ x ∈ S, degIn G S x) = (∑ x ∈ D, degIn G D x) + #Y * 3 + #Y * 3 := by
    rw [eq,sum_union sep]
    simp only [degIn_union sep,sum_add_distrib,pairs,reverseSum G Y D,
      sum_eq_zero none,add_zero]
  have card : #S = #D + #Y := by rw [eq,card_union_of_disjoint sep]
  by_contra! dense
  apply K.1
  exact smallAux cov eq (fun _ i _ j => ind _ (y i) _ (y j)) tr h ts cover
    (fun Q m _ i => single _ (ts _ m) _ (y i)) (by omega) (by omega)

theorem fourPerTriangle (cov : ∀ x, G.degree x = 5 → ∃ Q, x ∈ Q ∧ Triple G Q) (ky : DensityFour G)
    (low : ∀ y ∈ X, y ∉ highs G)
    (three : ∀ y ∈ X, degIn G (highs G) y = 3)
    (ind : ∀ x ∈ X, ∀ y ∈ X, ¬G.Adj x y)
    (single : ∀ Q, Triple G Q → ∀ x ∈ X, Single G Q x)
    (bound : ∀ Q, Triple G Q → (∑ x ∈ Q, degIn G X x) ≤ 4) :
    ColOn G (highs G ∪ X) 3 := by
  by_contra n
  let F := (highs G ∪ X).powerset.filter fun S => ¬ColOn G S 3
  obtain ⟨S,m,k⟩ := exists_min_image F Finset.card
    ⟨_,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),n⟩⟩
  obtain ⟨a,b⟩ := mem_filter.mp m
  have sub := mem_powerset.mp a
  have K : Crit G 3 S := by
    refine ⟨b,fun x l => by_contra fun t => ?_⟩
    exact (card_erase_lt_of_mem l).not_ge (k _ (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset ..).trans sub),t⟩))
  exact (sparseAux cov sub K low three ind single bound).not_ge (ky S K)

end Reopen.Door.Clear.Tri.Signed
