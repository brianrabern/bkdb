import MarkedEdges
import AgreeRows

/-! # Three disjoint rows suffice even with high four-cliques

A failure at three disjoint rows of length two would partition their
six entries into two monochromatic triples. The two-bit comparison
argument prevents this simultaneously at all the chosen blocks.
-/
namespace ThreeEdges.Forest
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest
open ThreeEdges.Fours ThreeEdges.Bits ThreeEdges.Rotate ThreeEdges.Cut
open scoped Classical
variable {V : Type} [DecidableEq V] {S L D H : Finset V}
    {G : SimpleGraph V} [DecidableRel G.Adj]

theorem six_size (R : Fin 3 → Finset V) (two : ∀ i, (R i).card = 2)
    (dis : Pairwise fun i j => Disjoint (R i) (R j)) :
    (univ.biUnion R).card = 6 := by
  rw [card_biUnion (show (↑(univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint R from
    fun i _ j _ n => dis n)]
  simp [two]

theorem avoid (R : Fin 3 → Finset V) (dis : Pairwise fun i j => Disjoint (R i) (R j))
    (c : V → Colour) (win : Safe (univ.biUnion R) c) (W : Finset ℕ)
    (same : ∀ i, (R i).image (number ∘ c) = W ∧ Set.InjOn (number ∘ c) ↑(R i)) : False := by
  obtain ⟨a,no⟩ := win
  let F := fun i => (R i).filter fun x => c x = a
  have part : (univ.biUnion R).filter (fun y => c y = a) = univ.biUnion F := by
    ext x
    simp [F,exists_and_right]
  have sep : (↑(univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint F :=
    fun _ _ _ _ ne => (dis ne).mono (filter_subset ..) (filter_subset ..)
  have count (i) (_ : i ∈ univ) : (F i).card = if number a ∈ W then 1 else 0 := by
    split
    next m =>
      rw [← (same i).1] at m
      obtain ⟨x,h,e⟩ := mem_image.mp m
      have u : c x = a := inj e
      apply card_eq_one.mpr
      refine ⟨x,eq_singleton_iff_unique_mem.mpr ⟨mem_filter.mpr ⟨h,u⟩,fun y l => ?_⟩⟩
      exact (same i).2 (mem_filter.mp l).1 h (congrArg number ((mem_filter.mp l).2.trans u.symm))
    next m =>
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro x l
      apply m
      rw [← (same i).1]
      exact mem_image.mpr ⟨x,(mem_filter.mp l).1,congrArg number (mem_filter.mp l).2⟩
  apply no
  rw [part,card_biUnion sep,sum_congr rfl count,sum_const,smul_eq_mul,card_univ,Fintype.card_fin]
  exact dvd_mul_right _ _

variable [Fintype V]

theorem six_contacts (ls : L ⊆ lo G S)
    (lim : ∀ x ∈ S, degIn G S x ≤ 5)
    (cap : ∀ x ∈ S \ L, degIn G (S \ L) x ≤ 3)
    (cl : Cluster G (S \ L))
    (rows : ∀ D, Component G L D → Slots.Rows 1 G (S \ L) D)
    : ColOn G S 4 := by
  classical
  rcases S.eq_empty_or_nonempty with rfl|⟨v,_⟩
  · exact ⟨fun _ => 0,by simp,by simp⟩
  let _ : Nonempty V := ⟨v⟩
  let H := S \ L
  let J := Row G L
  choose B sub conn r m size dis using fun t : J => rows t.val t.property
  let R (t : J) (i : Fin 3) := anchors G H (r t i)
  let U (t : J) := univ.biUnion (R t)
  let P := H.image (Rotate.box G H)
  have member (Q) (q : Q ∈ P) (x) (a : x ∈ Q) : x ∈ H ∧ Q = Rotate.box G H x := by
    obtain ⟨y,k,rfl⟩ := mem_image.mp q
    rcases mem_insert.mp a with rfl|l
    · exact ⟨k,rfl⟩
    obtain ⟨i,e⟩ := mem_anchors.mp l
    exact ⟨i,box_of_adj cl k i e⟩
  have val (Q) (q : Q ∈ P) (x) (a : x ∈ Q) : Q.card = degIn G H x + 1 := by
    rw [(member Q q x a).2,Rotate.box,card_insert_of_notMem (by simp [mem_anchors])]
    rfl
  have used (x) (t : J) (u : x ∈ U t) : x ∈ H ∧ 0 < degIn G t.val x := by
    obtain ⟨i,_,k⟩ := mem_biUnion.mp u
    obtain ⟨a,e⟩ := mem_anchors.mp k
    exact ⟨a,degIn_pos_iff.mpr ⟨_,sub t (mem_filter.mp (m t i)).1,e.symm⟩⟩
  have cost (x) : load U univ x ≤ degIn G L x := by
    unfold load
    rw [card_filter]
    apply le_trans _ (contact_sum x)
    apply sum_le_sum
    intro t _
    split
    next a => exact (used _ _ a).2
    exact Nat.zero_le _
  have total (x) (a : x ∈ H) : load U univ x + degIn G H x ≤ 5 :=
    (Nat.add_le_add_right (cost x) _).trans ((degrees ls x).le.trans (lim _ (mem_sdiff.mp a).1))
  have g : Data U univ P := by
    refine ⟨fun t _ => six_size (R t) (size t) (fun _ _ n => dis t _ _ n),?_,?_,?_,?_,?_,?_⟩
    · intro Q q W w n
      exact Finset.disjoint_left.mpr fun x a d => n
        ((member _ q x a).2.trans (member _ w x d).2.symm)
    · intro x
      by_cases a : x ∈ H
      · exact (Nat.le_add_right ..).trans (total x a)
      have z : load U univ x = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr
        fun t h => a (used _ _ (mem_filter.mp h).2).1)
      omega
    · intro Q q
      obtain ⟨x,a,rfl⟩ := mem_image.mp q
      rw [Rotate.box,card_insert_of_notMem (by simp [mem_anchors])]
      exact Nat.succ_le_succ (cap x a)
    · intro Q q two x i
      have := total _ (member Q q x i).1
      have := val Q q x i
      omega
    · intro Q q three x i
      have := total _ (member Q q x i).1
      have := val Q q x i
      omega
    intro Q q four x i
    have := total _ (member Q q x i).1
    have := val Q q x i
    omega
  obtain ⟨f,p,w⟩ := g.colour
  let c := number ∘ f
  have k (x) (_ : x ∈ H) : c x < 4 := bound _
  have proper (x) (a : x ∈ H) (y) (h : y ∈ H) (e : G.Adj x y) : c x ≠ c y :=
    fun eq => e.ne (p _ (mem_image_of_mem (Rotate.box G H) a) (mem_insert_self ..)
      (mem_insert_of_mem (mem_anchors.mpr ⟨h,e⟩)) (inj eq))
  have finish : ListCol G L (residual G S L c) := by
    apply list_components
    intro D d
    let t : J := ⟨D,d⟩
    by_contra no
    obtain ⟨W,h⟩ := Slots.common_nat ls d (sub t) (conn t)
      ⟨_,(mem_filter.mp (m t 0)).1⟩ k no
    exact avoid (R t) (fun _ _ n => dis t _ _ n) f (w t (mem_univ _)) W
      (fun i => h _ (m t i))
  obtain ⟨d,a,u⟩ := glue (fun x i => mem_range.mpr (k x i)) proper finish
  exact ⟨d,fun _ i => mem_range.mp (a _ i),u⟩

theorem obstruction (m : Core G S) :
    ∃ D, Component G (lo G S) D ∧ ¬Slots.Rows 1 G (hi G S) D := by
  by_contra! all
  exact m.crit.bad (six_contacts (L := lo G S) Subset.rfl m.degree
    (fun _ => high_ceiling m)
    (fun _ a _ b _ c => m.cluster _ _ _ (high m a) (high m b) (high m c)) all)

/-- When all low components are triangles, a critical core needs
both a high four and a high meeting some low triangle at least twice. -/
theorem repeated_triangle (m : Core G S) (large : 3 ≤ (hi G S).card)
    (tri : ∀ D, Component G (lo G S) D → D.card = 3 ∧ ∀ i ∈ D, degIn G D i = 2) :
    (∃ x ∈ hi G S, degIn G (hi G S) x = 3) ∧
    ∃ D, Component G (lo G S) D ∧ ∃ x ∈ hi G S, 2 ≤ degIn G D x := by
  constructor
  · by_contra! none
    apply Slots.cycles m large _ (fun D d => .inr (tri D d).2)
    intro x h
    have := none x h
    have := high_ceiling m h
    omega
  obtain ⟨D,d,no⟩ := obstruction m
  obtain ⟨size,reg⟩ := tri D d
  refine ⟨D,d,?_⟩
  by_contra! small
  apply no
  let v := (Fintype.equivFinOfCardEq (show Fintype.card ↥D = 3 by
    rw [Fintype.card_coe,size])).symm
  refine ⟨D,Subset.rfl,two_regular d.conn reg,fun i => v i,?_,?_,?_⟩
  · exact fun i => mem_filter.mpr ⟨(v i).property,by simp [anchors]⟩
  · intro i
    change degIn G (hi G S) (v i) = 2
    have k := part (G := G) (S := S) (v i)
    rw [← d.degree (v i).property,reg _ (v i).property,(mem_filter.mp (d.sub (v i).property)).2] at k
    omega
  intro i j ne
  refine Finset.disjoint_left.mpr fun x a b => ?_
  obtain ⟨hx,e⟩ := mem_anchors.mp a
  have n : (v i).val ≠ (v j).val := fun k => ne (v.injective (Subtype.ext k))
  have sub : {(v i).val,(v j).val} ⊆ anchors G D x :=
    insert_subset (mem_anchors.mpr ⟨(v i).property,e.symm⟩)
      (singleton_subset_iff.mpr (mem_anchors.mpr ⟨(v j).property,(mem_anchors.mp b).2.symm⟩))
  have k := card_le_card sub
  rw [card_pair n] at k
  exact (small x hx).not_ge k

end ThreeEdges.Forest
