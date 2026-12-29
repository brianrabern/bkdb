import TreeRequests

/-! # The number of low vertices in fours

Each bridge removes two exits and merges two requests into one. The final bound is independent of the
number and sizes of the trees.
-/
namespace ThreeEdges.Slots
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.V3.Partition
open ThreeEdges.Fours ThreeEdges.Bits ThreeEdges.Cut
open scoped Classical
variable {V : Type} [DecidableEq V] {S L D H : Finset V}
  {G : SimpleGraph V} [DecidableRel G.Adj]

theorem four_cost (t : FourTree G D) : 2 * incidences G D + 4 ≤ 7 * D.card := by
  induction t with
  | @node Q cl size =>
    have d (v) (h : v ∈ Q) : degIn G Q v = 3 := by have := cl.degIn_add_one h; omega
    rw [incidences,sum_congr rfl d,sum_const,smul_eq_mul,size]
  | join _ _ e l r =>
    have := e.incidence_bound Subset.rfl Subset.rfl
    rw [card_union_of_disjoint e.disj]
    omega

theorem four_exits (ls : L ⊆ lo G S) (d : Component G L D) (tree : FourTree G D) :
    D.card + 4 ≤ 2 * crossing G D (S \ L) := by
  have k (i) (a : i ∈ D) : degIn G D i + degIn G (S \ L) i = 4 := by
    rw [d.degree a,degrees ls]; exact (mem_filter.mp (ls (d.sub a))).2
  have sum := sum_congr (s₁ := D) rfl k
  rw [sum_add_distrib,sum_const,smul_eq_mul,← incidences,← crossing] at sum
  rw [crossing_comm]
  have := four_cost tree
  omega

theorem outside_balance (m : Core G S) (ls : L ⊆ lo G S) :
    incidences G (S \ L) + crossing G L (S \ L) =
      4 * (S \ L).card + (hi G S).card := by
  have k (x) (a : x ∈ S \ L) : degIn G (S \ L) x + degIn G L x =
      4 + if x ∈ hi G S then 1 else 0 := by
    rw [add_comm,degrees ls]
    split
    next h => exact (high m h).2
    next h =>
      have l : x ∈ lo G S := by
        by_contra n
        exact h (mem_sdiff.mpr ⟨(mem_sdiff.mp a).1,n⟩)
      exact (mem_filter.mp l).2
  have eq : (S \ L).filter (· ∈ hi G S) = hi G S := by
    ext x
    refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp h).1,fun a => (mem_sdiff.mp h).2 (ls a)⟩
  have t := sum_congr (s₁ := S \ L) rfl k
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,← card_filter,eq,mul_comm] at t
  exact t

variable [Fintype V]

omit [Fintype V] in
theorem old_count (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) :
    2 * (oldPairs G H).card ≤ incidences G H := by
  have t := sum_le_sum (s := H) (fun x a => through (G := G) x a)
  simp only [card_filter] at t
  rw [sum_comm] at t
  have k (e : ↥(oldPairs G H)) (_ : e ∈ (oldPairs G H).attach) :
      (∑ x ∈ H, if x ∈ e.val then 1 else 0) = 2 := by
    obtain ⟨u,n,_⟩ := old_iff.mp e.property
    rw [← card_filter,show H.filter (· ∈ e.val) = e.val by
      ext x; exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨u h,h⟩⟩,n]
  rw [sum_congr rfl k,sum_const,smul_eq_mul,card_attach,mul_comm] at t
  exact t

theorem tree_toll (m : Core G S) (big : 5 < S.card) (ls : L ⊆ lo G S)
    (trees : ∀ D, Component G L D → FourTree G D) :
    crossing G L (S \ L) + 2 ≤ (hi G S).card + 2 * Fintype.card (Row G L) := by
  have p : (S \ L).Nonempty := by
    obtain ⟨v,_⟩ := m.crit.crit.nonempty
    obtain ⟨x,h,_⟩ := other m big v
    exact ⟨x,mem_sdiff.mpr ⟨(mem_sdiff.mp h).1,fun i => (mem_sdiff.mp h).2 (ls i)⟩⟩
  have k := (tree_expansion m big ls trees Subset.rfl p).trans_le (card_le_univ _)
  simp only [Request,Fintype.card_sum,Fintype.card_coe] at k
  have := old_count G (S \ L)
  have := outside_balance m ls
  omega

theorem tree_count (m : Core G S) (big : 5 < S.card) (ls : L ⊆ lo G S)
    (trees : ∀ D, Component G L D → FourTree G D) :
    L.card + 4 ≤ 2 * (hi G S).card := by
  have t := tree_toll m big ls trees
  have cover : L ⊆ univ.biUnion (fun d : Row G L => d.val) := by
    intro x a
    obtain ⟨D,p,i⟩ := component_exists G a
    exact mem_biUnion.mpr ⟨⟨D,p⟩,mem_univ _,i⟩
  have total := (card_le_card cover).trans card_biUnion_le
  have k := sum_le_sum (s := univ) (fun d : Row G L => fun _ =>
    four_exits ls d.property (trees _ d.property))
  rw [sum_add_distrib,sum_const,smul_eq_mul,card_univ,← mul_sum] at k
  have u : (∑ d : Row G L, crossing G d.val (S \ L)) ≤ crossing G L (S \ L) := by
    unfold crossing
    rw [sum_comm]
    exact sum_le_sum fun x _ => contact_sum x
  omega

theorem packed_count (m : Core G S) (big : 5 < S.card) :
    (packed G S).card + 4 ≤ 2 * (hi G S).card := by
  have sub : packed G S ⊆ lo G S := filter_subset ..
  apply tree_count m big sub
  intro D comp
  apply covered_tree m big (comp.sub.trans sub) comp.nonempty comp.conn
  intro i a
  obtain ⟨Q,s,h,n,c⟩ := (mem_filter.mp (comp.sub a)).2
  refine ⟨Q,?_,h,n,c⟩
  intro j b
  by_cases e : i = j
  · exact e ▸ a
  exact comp.closed _ a _ (mem_filter.mpr ⟨s b,Q,s,b,n,c⟩) (c _ h _ b e)

end ThreeEdges.Slots
