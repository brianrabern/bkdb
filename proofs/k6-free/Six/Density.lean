import Six.LocalCount
import Six.Kernel

/-! # From four-critical density to a lower bound at degree six

The Moore–Smith-Roberge density theorem is a hypothesis, never an axiom.
The crossing inequality is proved in Six.Kernel.
-/
open Finset
open BK9.K6Free (e2 e2_erase colOn_union_add)
namespace BK9.Six
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S J R I : Finset V} {x y : V}

/-- Theorem 1.6 of Moore and Smith-Roberge (arXiv:2012.01503), in degree-sum
form for induced vertex-critical subgraphs. An edge-minimal spanning
obstruction gives this form from the published critical-graph statement. -/
def DensityFour (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  G.CliqueFree 3 → ∀ S, Crit G 3 S → 10 * S.card + 4 ≤ 3 * e2 G S

omit [Fintype V] in
theorem cut_degrees (c : Crit G 3 S) (four : ∀ v ∈ S, degIn G S v ≤ 4) :
    Disjoint (lows G S) (highs G S) ∧ lows G S ∪ highs G S = S ∧
    e2 G S = 3 * S.card + (highs G S).card := by
  have dis : Disjoint (lows G S) (highs G S) := by
    refine disjoint_left.mpr fun _ h j => ?_
    have := (low_mem.mp h).2
    have := (mem_highs.mp j).2
    omega
  have eq : lows G S ∪ highs G S = S := by
    refine Subset.antisymm (union_subset (filter_subset _ _) (filter_subset _ _)) ?_
    intro v hv
    have := c.le_degIn hv
    have := four v hv
    by_cases h : degIn G S v = 3
    · exact mem_union_left _ (low_mem.mpr ⟨hv,h⟩)
    exact mem_union_right _ (mem_highs.mpr ⟨hv,by omega⟩)
  refine ⟨dis,eq,?_⟩
  have i := card_union_of_disjoint dis
  rw [eq] at i
  have l := sum_union (f := fun v => degIn G S v) dis
  rw [eq,sum_const_nat (m := 3) (s := lows G S) (fun v h => (low_mem.mp h).2),
    sum_const_nat (m := 4) (s := highs G S) (fun v h => (mem_highs.mp h).2)] at l
  unfold e2
  omega

omit [Fintype V] in
theorem strict (c : Crit G 3 S) (four : ∀ v ∈ S, degIn G S v ≤ 4)
    (sub : I ⊆ highs G S) (ind : ∀ i ∈ I, ∀ j ∈ I, ¬ G.Adj i j) (ne : I.Nonempty) :
    2 * I.card + (highs G S).card < S.card + crossing G (highs G S) I := by
  obtain ⟨dis,eq,_⟩ := cut_degrees c four
  have l := card_union_of_disjoint dis
  rw [eq] at l
  have k := crossing_strict c (filter_subset (fun v => degIn G S v = 3) S)
    (sub.trans (filter_subset _ _)) (fun _ i => (low_mem.mp i).2)
    (fun _ i => (mem_highs.mp (sub i)).2) (Or.inr ind) (by have := card_pos.mpr ne; omega)
  have e : crossing G (lows G S) I + crossing G (highs G S) I = I.card * 4 := by
    unfold crossing
    rw [← sum_add_distrib]
    apply sum_const_nat
    intro v hv
    rw [← degIn_union dis,eq]
    exact (mem_highs.mp (sub hv)).2
  change crossing G (lows G S) I < (lows G S).card + 2 * I.card at k
  omega

omit [Fintype V] in
theorem twice_degree {A : Finset V} (hx : x ∈ A) :
    2 * degIn G A x ≤ e2 G A := by
  have := e2_erase (G := G) hx
  omega

omit [Fintype V] in
theorem link_lower (c : Crit G 3 S) (four : ∀ v ∈ S, degIn G S v ≤ 4)
    (den : 10 * S.card + 4 ≤ 3 * e2 G S) :
    4 ≤ links G S ∧ ∃ x ∈ highs G S, ∃ y ∈ highs G S, G.Adj x y := by
  have d := (cut_degrees c four).2.2
  have edges : ∃ x ∈ highs G S, ∃ y ∈ highs G S, G.Adj x y := by
    by_contra! no
    have z := strict c four (Subset.refl (highs G S)) no (card_pos.mp (by omega))
    have e : crossing G (highs G S) (highs G S) = 0 := by
      refine sum_eq_zero fun v hv => ?_
      rw [degIn,card_eq_zero]
      exact eq_empty_of_forall_notMem fun u hu =>
        no v hv u (mem_anchors.mp hu).1 (mem_anchors.mp hu).2
    omega
  refine ⟨?_,edges⟩
  obtain ⟨a,ha,b,hb,e⟩ := edges
  let H := highs G S
  have v : 1 ≤ degIn G H a := degIn_pos_iff.mpr ⟨_,hb,e⟩
  change 4 ≤ e2 G H
  by_contra! small
  have r := e2_erase (G := G) ha
  have ind : ∀ i ∈ H.erase a, ∀ j ∈ H.erase a, ¬ G.Adj i j := by
    intro i hi j hj ij
    have t := twice_degree (G := G) hi
    have q : 0 < degIn G (H.erase a) i := degIn_pos_iff.mpr ⟨_,hj,ij⟩
    unfold H at *
    omega
  have t := strict c four (erase_subset a H) ind ⟨b,mem_erase.mpr ⟨e.ne.symm,hb⟩⟩
  have i : crossing G H (H.erase a) + degIn G H a = e2 G H :=
    sum_erase_add _ _ ha
  rw [card_erase_of_mem ha] at t
  unfold H at *
  omega

omit [DecidableEq V] [Fintype V] in
theorem e2_mono {A B : Finset V} (s : A ⊆ B) : e2 G A ≤ e2 G B :=
  (sum_le_sum (s := A) (fun i _ => degIn_mono (G := G) s i)).trans
    (sum_le_sum_of_subset s)

omit [Fintype V] in
theorem no_edges {A : Finset V} (l : e2 G A < 2) : ColOn G A 1 := by
  refine ⟨fun _ => 0,by simp,fun i hi j hj e => ?_⟩
  have t := twice_degree (G := G) hi
  have k : 0 < degIn G A i := degIn_pos_iff.mpr ⟨_,hj,e⟩
  omega

/- A non-bipartite triangle-free graph still has at least three edges
after any one vertex is deleted. -/
omit [Fintype V] in
theorem sparse_delete (free : G.CliqueFree 3) {A : Finset V} {a : V}
    (few : e2 G (A.erase a) ≤ 4) : ColOn G A 2 := by
  by_contra bad
  obtain ⟨C,sub,c⟩ := exists_crit _ bad
  have r : e2 G (C.erase a) ≤ 4 :=
    (e2_mono (erase_subset_erase _ sub)).trans few
  by_cases i : a ∈ C
  · let N := anchors G C a
    let B := C \ N
    have ns : N ⊆ C := filter_subset _ _
    have ab : a ∈ B := mem_sdiff.mpr ⟨i,fun h => (mem_anchors.mp h).2.ne rfl⟩
    have nc : ColOn G N 1 := by
      refine ⟨fun _ => 0,by simp,fun u hu v hv uv => ?_⟩
      exact (no_common free (mem_anchors.mp hv).2 (mem_anchors.mp hu).2.symm uv).elim
    have eq : N ∪ B = C := union_sdiff_of_subset ns
    have m : 3 ≤ B.card := by
      by_contra! l
      have k : ColOn G B 1 := by
        refine (K6Free.colOn_union_of_no_edges (K6Free.colOn_of_card_le
          (S := {a}) (by simp)) (K6Free.colOn_of_card_le (S := B.erase a)
          (by rw [card_erase_of_mem ab]; omega)) ?_).mono ?_
        · intro u hu v hv _ e
          rw [mem_singleton.mp hu] at e
          have j := mem_sdiff.mp (mem_erase.mp hv).2
          exact j.2 (mem_anchors.mpr ⟨j.1,e⟩)
        intro v hv
        by_cases n : v = a
        · exact mem_union_left _ (mem_singleton.mpr n)
        exact mem_union_right _ (mem_erase.mpr ⟨n,hv⟩)
      exact c.1 (eq ▸ colOn_union_add nc k)
    have n : 2 ≤ N.card := c.le_degIn i
    have add := card_union_of_disjoint (show Disjoint N B from disjoint_sdiff)
    rw [eq] at add
    have q := sum_le_sum (s := C) fun v h => c.le_degIn h
    rw [sum_const,smul_eq_mul] at q
    have t := e2_erase (G := G) i
    change e2 G (C.erase a) + 2 * N.card = e2 G C at t
    change C.card * 2 ≤ e2 G C at q
    omega
  rw [erase_eq_of_notMem i] at r
  have l := sum_le_sum (s := C) fun v h => c.le_degIn h
  rw [sum_const,smul_eq_mul] at l
  change C.card * 2 ≤ e2 G C at l
  exact c.1 (K6Free.colOn_of_card_le (by omega))

omit [Fintype V] in
theorem few_high_edges (c : Crit G 3 S) (free : G.CliqueFree 3)
    (four : ∀ v ∈ S, degIn G S v ≤ 4) (den : 10 * S.card + 4 ≤ 3 * e2 G S)
    (small : links G S ≤ 4) : 6 ≤ (highs G S).card := by
  obtain ⟨dis,eq,deg⟩ := cut_degrees c four
  have add := card_union_of_disjoint dis
  rw [eq] at add
  let L := lows G S
  let H := highs G S
  have sum : ∀ A : Finset V, crossing G L A + crossing G H A = ∑ v ∈ A, degIn G S v := by
    intro A
    unfold crossing
    rw [← sum_add_distrib]
    exact sum_congr rfl fun v _ => by rw [← degIn_union dis,eq]
  have l := sum L
  have h := sum H
  rw [sum_const_nat (m := 3) (fun _ i => (low_mem.mp i).2),crossing_comm G H L] at l
  rw [sum_const_nat (m := 4) (fun _ i => (mem_highs.mp i).2)] at h
  change e2 G L + crossing G L H = L.card * 3 at l
  change crossing G L H + links G S = H.card * 4 at h
  by_contra! low
  have r : e2 G L ≤ 2 := by unfold L H at *; omega
  have hh : e2 G H ≤ 4 := small
  by_cases has : ∃ a ∈ L, ∃ b ∈ L, G.Adj a b
  · obtain ⟨a,i,b,j,e⟩ := has
    have u := e2_erase (G := G) i
    have v : 0 < degIn G L a := degIn_pos_iff.mpr ⟨_,j,e⟩
    have first := no_edges (G := G) (A := L.erase a) (by omega)
    have second := sparse_delete (G := G) free (A := insert a H) (a := a)
      (by rw [erase_insert (disjoint_left.mp dis i)]; exact hh)
    apply c.1
    apply (colOn_union_add first second).mono
    change L ∪ H = S at eq
    rw [← eq]
    intro z hz
    simp only [mem_union,mem_insert,mem_erase] at hz ⊢
    grind
  push Not at has
  have first : ColOn G L 1 := ⟨fun _ => 0,by simp,fun i hi j hj ij => (has i hi j hj ij).elim⟩
  obtain ⟨a,_⟩ := c.nonempty
  have second := sparse_delete free ((e2_mono (erase_subset a H)).trans hh)
  exact c.1 (eq ▸ colOn_union_add first second)

omit [Fintype V] in
theorem even_links (G : SimpleGraph V) [DecidableRel G.Adj] (J : Finset V) :
    ∃ k, links G J = 2 * k := by
  suffices ∀ A : Finset V, ∃ k, e2 G A = 2 * k from this _
  intro A
  induction A using Finset.induction_on with
  | empty => exact ⟨0,by simp [e2]⟩
  | @insert a A ha ih =>
    obtain ⟨k,e⟩ := ih
    exact ⟨k + degIn G A a,by rw [K6Free.e2_insert ha,e]; omega⟩

/-- The extra numerical input needed for the threshold is the density
bound at four, applied only to a critical subset of the unrestricted side. -/
theorem counterexample_bounds (d : ∀ v, G.degree v ≤ 6) (free : G.CliqueFree 3)
    (density : DensityFour G) (bad : ¬ G.Colorable 5) :
    94 ≤ (saturated G).card ∧ 138 ≤ Fintype.card V := by
  obtain ⟨A,B,b⟩ := exists_best G
  have no : ¬ ColOn G A 3 := by
    intro col
    apply bad
    rw [← colOn_univ_iff,← b.1.1.2.1]
    exact colOn_union_add col b.1.1.2.2
  obtain ⟨T,t,c⟩ := exists_crit A no
  have four := fun v (hv : v ∈ T) => (degIn_mono (G := G) t v).trans (max_four d b.1 (t hv))
  have den := density free T c
  obtain ⟨m,x,hx,_⟩ := link_lower c four den
  have l := few_high_edges c free four den
  have eq := (cut_degrees c four).2.2
  have sub : highs G T ⊆ highs G A := fun _ h =>
    mem_highs.mpr (lift_high d b.1 t (mem_highs.mp h)).1
  have h := card_le_card sub
  have k : links G T ≤ links G A :=
    (sum_le_sum (s := highs G T) (fun i _ => degIn_mono (G := G) sub i)).trans
      (sum_le_sum_of_subset sub)
  have : Nonempty V := ⟨x⟩
  obtain ⟨w⟩ := ledger d free b
  have ht : 3 ≤ (highs G T).card := by
    have i := mem_highs.mp hx
    have z := card_le_card (show anchors G T x ⊆ T.erase x from fun _ j =>
      mem_erase.mpr ⟨(mem_anchors.mp j).2.ne.symm,(mem_anchors.mp j).1⟩)
    rw [card_erase_of_mem i.1] at z
    have l4 : (anchors G T x).card = 4 := i.2
    omega
  obtain ⟨_,ev⟩ := even_links G A
  by_cases many : 6 ≤ links G A
  · have := w.total
    have := w.order
    constructor <;> omega
  have low := l (by omega)
  have i := w.local_paths c t (live_inside sub (by omega))
  obtain ⟨dis,union,_⟩ := cut_degrees c four
  have j := card_union_of_disjoint dis
  rw [union] at j
  have a := w.paths
  have p := w.size
  have r := w.right
  have v := w.left
  have card := card_union_of_disjoint b.1.1.1
  rw [b.1.1.2.1,card_univ] at card
  constructor
  · have u := card_union_of_disjoint (show Disjoint (saturated G ∩ A) (saturated G ∩ B) from
      disjoint_left.mpr fun _ z q => disjoint_left.mp b.1.1.1 (mem_inter.mp z).2 (mem_inter.mp q).2)
    rw [← inter_union_distrib_left,b.1.1.2.1,inter_univ] at u
    by_cases p6 : (highs G T).card = 6 <;> by_cases p7 : (highs G T).card = 7 <;> omega
  have u := r.trans (card_le_card inter_subset_right)
  have q := w.lower_cut
  have z := w.upper_cut
  by_cases p6 : (highs G T).card = 6 <;> by_cases p7 : (highs G T).card = 7 <;> omega

theorem five_of_at_most_ninety_three (d : ∀ v, G.degree v ≤ 6) (free : G.CliqueFree 3)
    (density : DensityFour G) (small : (saturated G).card ≤ 93) : G.Colorable 5 :=
  by_contra fun bad => (counterexample_bounds d free density bad).1.not_gt (Nat.lt_succ_of_le small)

theorem five_of_order_le_137 (d : ∀ v, G.degree v ≤ 6) (free : G.CliqueFree 3)
    (density : DensityFour G) (small : Fintype.card V ≤ 137) : G.Colorable 5 :=
  by_contra fun bad => (counterexample_bounds d free density bad).2.not_gt (Nat.lt_succ_of_le small)

end BK9.Six
