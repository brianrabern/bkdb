import RowReserve

/-! # The part of a row family that has to be repaired

Choose a smallest maximizer of 2|A| - |N(A)|. Its complement can
reserve two contacts per row without using any member of N(A).
-/
namespace ThreeEdges.Borrow
open Finset SimpleGraph BK9 BK9.V3 ThreeEdges.Fours ThreeEdges.Cut
open scoped Classical
variable {T V : Type} [DecidableEq V] {R : T → Finset V} {A : Finset T}

def deficit (R : T → Finset V) (A : Finset T) : ℤ :=
  2 * (A.card : ℤ) - (A.biUnion R).card

structure Peak (R : T → Finset V) (A : Finset T) : Prop where
  best : ∀ B, deficit R B ≤ deficit R A
  least : ∀ B, deficit R A ≤ deficit R B → A.card ≤ B.card

theorem peak_exists [Fintype T] (R : T → Finset V) : ∃ A, Peak R A := by
  classical
  obtain ⟨M,_,best⟩ := exists_max_image univ (deficit R) univ_nonempty
  let X := univ.filter fun B => deficit R M ≤ deficit R B
  obtain ⟨A,h,k⟩ := exists_min_image X card ⟨M,mem_filter.mpr ⟨mem_univ _,le_rfl⟩⟩
  have t := (mem_filter.mp h).2
  exact ⟨A,fun B => (best B (mem_univ B)).trans t,
    fun B p => k B (mem_filter.mpr ⟨mem_univ _,t.trans p⟩)⟩

theorem Peak.private_le [DecidableEq T] (m : Peak R A) {i} (a : i ∈ A) :
    (R i \ (A.erase i).biUnion R).card ≤ 1 := by
  have lt : deficit R (A.erase i) < deficit R A :=
    lt_of_not_ge fun h => (card_erase_lt_of_mem a).not_ge (m.least _ h)
  have eq : (A.erase i).biUnion R ∪ R i = A.biUnion R := by
    rw [union_comm,← biUnion_insert,insert_erase a]
  have t := card_sdiff_add_card_inter (R i) ((A.erase i).biUnion R)
  have k := card_union_add_card_inter (R i) ((A.erase i).biUnion R)
  rw [union_comm,eq] at k
  unfold deficit at lt
  rw [card_erase_of_mem a] at lt
  have := card_pos.mpr (show A.Nonempty from ⟨_,a⟩)
  omega

theorem Peak.outside [DecidableEq T] (m : Peak R A) (B : Finset T) :
    2 * (B \ A).card ≤ (B.biUnion R \ A.biUnion R).card := by
  have t := m.best (B ∪ A)
  unfold deficit at t
  have eq : (B ∪ A).biUnion R = B.biUnion R ∪ A.biUnion R := by
    ext x
    simp only [mem_biUnion,mem_union,or_and_right,exists_or]
  rw [eq] at t
  have := card_union_add_card_inter B A
  have := card_sdiff_add_card_inter B A
  have := card_union_add_card_inter (B.biUnion R) (A.biUnion R)
  have := card_sdiff_add_card_inter (B.biUnion R) (A.biUnion R)
  omega

/-- After changing rows inside the old neighbourhood, any
surviving shortfall must already occur inside. -/
theorem Peak.localize [DecidableEq T] (m : Peak R A) {Q : T → Finset V}
    (same : ∀ i, i ∉ A → Q i = R i)
    (inside : ∀ i ∈ A, Q i ⊆ A.biUnion R)
    (B : Finset T) : deficit Q B ≤ deficit Q (B ∩ A) := by
  let C := (B \ A).biUnion R \ A.biUnion R
  have inc : (B ∩ A).biUnion Q ∪ C ⊆ B.biUnion Q := by
    intro x h
    rcases mem_union.mp h with l|l
    · obtain ⟨i,t,u⟩ := mem_biUnion.mp l
      exact mem_biUnion.mpr ⟨i,(mem_inter.mp t).1,u⟩
    obtain ⟨i,t,u⟩ := mem_biUnion.mp (mem_sdiff.mp l).1
    obtain ⟨b,n⟩ := mem_sdiff.mp t
    exact mem_biUnion.mpr ⟨i,b,by rw [same i n];exact u⟩
  have dis : Disjoint ((B ∩ A).biUnion Q) C := by
    apply Finset.disjoint_left.mpr
    intro x h c
    obtain ⟨i,t,u⟩ := mem_biUnion.mp h
    exact (mem_sdiff.mp c).2 (inside _ (mem_inter.mp t).2 u)
  have bound := card_le_card inc
  rw [card_union_of_disjoint dis] at bound
  have k := m.outside (B \ A)
  rw [Finset.sdiff_idem] at k
  change 2 * (B \ A).card ≤ C.card at k
  have := card_sdiff_add_card_inter B A
  unfold deficit
  omega

theorem Peak.reserve [Finite T] (m : Peak R A) :
    ∃ P, Packs R P ∧ ∀ i ∉ A, (P i).card = 2 ∧ Disjoint (P i) (A.biUnion R) := by
  classical
  let J := {i // i ∉ A}
  let N := A.biUnion R
  let M := fun e : J × Bool => R e.1.val \ N
  have cover (B : Finset (J × Bool)) : B.card ≤ (B.biUnion M).card := by
    let C := B.image (fun e => e.1.val)
    have out : C \ A = C := by
      apply Finset.sdiff_eq_self_of_disjoint
      apply Finset.disjoint_left.mpr
      intro x a k
      obtain ⟨e,_,rfl⟩ := mem_image.mp a
      exact e.1.property k
    have hi : B.card ≤ 2 * C.card := by
      let f := fun e : J × Bool => (e.1.val,e.2)
      have inj : Function.Injective f := fun _ _ e =>
        Prod.ext (Subtype.ext (congrArg Prod.fst e)) (congrArg (fun z : T × Bool => z.2) e)
      have s : B.image f ⊆ C ×ˢ (univ : Finset Bool) := by
        intro x a
        obtain ⟨e,b,rfl⟩ := mem_image.mp a
        exact mem_product.mpr ⟨mem_image_of_mem _ b,mem_univ _⟩
      have h := card_le_card s
      rw [card_image_of_injective _ inj,card_product,card_univ,Fintype.card_bool,mul_comm] at h
      exact h
    have k := m.outside C
    rw [out] at k
    apply (hi.trans k).trans
    apply card_le_card
    intro x a
    obtain ⟨l,r⟩ := mem_sdiff.mp a
    obtain ⟨i,h,t⟩ := mem_biUnion.mp l
    obtain ⟨e,u,rfl⟩ := mem_image.mp h
    exact mem_biUnion.mpr ⟨e,u,mem_sdiff.mpr ⟨t,r⟩⟩
  obtain ⟨f,inj,hit⟩ := (all_card_le_biUnion_card_iff_existsInjective' M).mp cover
  let P := fun i => (R i \ N).filter fun x => ∃ e : J × Bool, e.1.val = i ∧ f e = x
  refine ⟨P,⟨fun _ => (filter_subset ..).trans sdiff_subset,?_⟩,?_⟩
  · intro i j x a b
    obtain ⟨e,k,r⟩ := (mem_filter.mp a).2
    obtain ⟨d,l,s⟩ := (mem_filter.mp b).2
    exact k.symm.trans ((congrArg (fun z : J × Bool => z.1.val) (inj (r.trans s.symm))).trans l)
  intro i h
  let j : J := ⟨i,h⟩
  have eq : P i = {f (j,false),f (j,true)} := by
    have mem (b) : f (j,b) ∈ P i := mem_filter.mpr ⟨hit _,(j,b),rfl,rfl⟩
    refine Subset.antisymm ?_ (insert_subset (mem false) (singleton_subset_iff.mpr (mem true)))
    intro x a
    obtain ⟨⟨v,b⟩,k,rfl⟩ := (mem_filter.mp a).2
    have e : v = j := Subtype.ext k
    subst v
    cases b <;> simp
  exact ⟨by rw [eq,card_pair (fun e => Bool.false_ne_true (congrArg Prod.snd (inj e)))],
    Finset.disjoint_left.mpr fun _ a k => (mem_sdiff.mp (mem_filter.mp a).1).2 k⟩

variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}

def Rows (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (R : Row G (lo G S) → Finset V) :=
  (∀ d, ∃ i ∈ d.val, R d ⊆ anchors G (hi G S) i) ∧
  (∀ d, ∀ x ∈ R d, ∀ y ∈ R d, ¬ G.Adj x y)

variable {B : Finset (Row G (lo G S))} {M : Row G (lo G S) → Finset V}

/-- Full freedom to pick a new endpoint inside the neighbourhood.
An independent set meeting any one row twice per component suffices. -/
theorem no_group (m : Core G S) (two : ∀ x ∈ hi G S, degIn G (hi G S) x ≤ 2)
    (rows : Rows G S M) (peak : Peak M B)
    {U : Finset V} (inc : U ⊆ B.biUnion M)
    (ind : ∀ x ∈ U, ∀ y ∈ U, ¬ G.Adj x y) :
    ∃ d ∈ B, ∀ i ∈ d.val, ((anchors G (hi G S) i) ∩ U).card ≤ 1 := by
  classical
  by_contra! ok
  choose v hv many using ok
  let Q := fun d => if h : d ∈ B then anchors G (hi G S) (v d h) ∩ U else M d
  obtain ⟨P,pack,out⟩ := peak.reserve
  let F := fun d => if d ∈ B then ∅ else P d
  apply m.crit.bad
  refine colour_cover (L := lo G S) Subset.rfl two
    (fun x a y b z t => m.cluster x y z (high m a) (high m b) (high m t)) Q ?_ ?_
    ⟨F,U,⟨?_,?_⟩,ind,?_⟩
  · intro d
    by_cases t : d ∈ B
    · exact ⟨_,hv _ t,by simp only [Q,dite_eq_left t];exact inter_subset_left⟩
    simpa [Q,t] using rows.1 d
  · intro d
    by_cases t : d ∈ B
    · simp only [Q,dite_eq_left t]
      exact fun x a y b => ind x (mem_inter.mp a).2 y (mem_inter.mp b).2
    simpa [Q,t] using rows.2 d
  · intro d
    by_cases t : d ∈ B
    · simp [F,t]
    simpa [F,Q,t] using pack.sub d
  · intro i j x a b
    have s (d) : F d ⊆ P d := by unfold F;split <;> simp
    exact pack.unique (s i a) (s j b)
  intro d
  by_cases t : d ∈ B
  · obtain ⟨x,a,y,b,n⟩ := one_lt_card.mp (many d t)
    left
    unfold Hit
    simp only [Q,dite_eq_left t]
    exact ⟨x,a,y,b,n,(mem_inter.mp a).2,(mem_inter.mp b).2⟩
  right
  simp only [F,ite_eq_right t]
  exact ⟨(out d t).1,Disjoint.mono_right inc (out d t).2⟩

/-- Even simultaneous changes on B leave a deficit of two inside B.
Off B use the original rows. -/
theorem reselect (m : Core G S) (two : ∀ x ∈ hi G S, degIn G (hi G S) x ≤ 2)
    (peak : Peak M B)
    (Q : Row G (lo G S) → Finset V) (rows : Rows G S Q) (large : ∀ d, 3 ≤ (Q d).card)
    (same : ∀ d, d ∉ B → Q d = M d)
    (inside : ∀ d ∈ B, Q d ⊆ B.biUnion M) :
    ∃ C ⊆ B, (C.biUnion Q).card + 2 ≤ 2 * C.card := by
  classical
  obtain ⟨A,h⟩ := two_short m two Q rows.1 rows.2 large
  have k := peak.localize same inside A
  unfold deficit at k
  exact ⟨A ∩ B,inter_subset_right,by omega⟩

end ThreeEdges.Borrow
