import CoreBalance
import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Fintype

/-! # Cuts through independent low vertices

Among the 24 alignments of the two palettes, an ordinary edge spoils six.
A low split three to one costs at most six, a low split two to two only four.
-/
namespace ThreeEdges.LowCuts
open Finset SimpleGraph BK9 BK9.V3
abbrev C := Fin 4
abbrev P := Equiv.Perm C

private theorem total : (univ : Finset P).card = 24 := by
  rw [card_univ,Fintype.card_perm,Fintype.card_fin]
  rfl

private def fiber (T U : Finset C) : Finset P := univ.filter fun p => T.image p = U

private theorem move (T U W : Finset C) (same : U.card = W.card) :
    (fiber T U).card ≤ (fiber T W).card := by
  let e := U.equivOfCardEq same
  let q : P := Equiv.extendSubtype e
  have hs : U.image q = W := by
    apply eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact Equiv.extendSubtype_mem e _ hj
    rw [card_image_of_injective _ q.injective,same]
  apply card_le_card_of_injOn (fun p : P => p.trans q)
  · intro p hp
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    change T.image (q ∘ p) = W
    rw [← image_image,(mem_filter.mp hp).2,hs]
  intro p _ r _ eq
  exact Equiv.ext fun i => q.injective (congrArg (fun z : P => z i) eq)

private theorem count (T U : Finset C) :
    (Nat.choose 4 T.card) * (fiber T U).card ≤ 24 := by
  by_cases empty : fiber T U = ∅
  · simp [empty]
  obtain ⟨p,hp⟩ := ne_empty_iff_nonempty.mp empty
  have same : U.card = T.card := by
    rw [← (mem_filter.mp hp).2,card_image_of_injective _ p.injective]
  let D := powersetCard T.card (univ : Finset C)
  have n : D.card = Nat.choose 4 T.card := by simp [D,C]
  have dis : (D : Set (Finset C)).PairwiseDisjoint (fiber T) := by
    intro x _ y _ ne
    exact disjoint_left.mpr fun i a b => ne (((mem_filter.mp a).2).symm.trans (mem_filter.mp b).2)
  have le := sum_le_sum (s := D) (fun W h => move T U W (same.trans (mem_powersetCard.mp h).2.symm))
  rw [sum_const,smul_eq_mul,n,← card_biUnion dis] at le
  exact le.trans ((card_le_card (subset_univ _)).trans total.le)


private def spoiled (T U : Finset C) : Finset P :=
  univ.filter fun p => T.image p ∪ U = univ

private theorem cost {T U : Finset C} {a b : ℕ}
    (l : T.card ≤ a) (r : U.card ≤ b) (sum : a + b = 4) (left : 0 < a) (right : 0 < b) :
    (spoiled T U).card ≤ if a = 2 then 4 else 6 := by
  have tight {p} (hp : p ∈ spoiled T U) :
      T.card = a ∧ T.image p = Uᶜ := by
    have cov := (mem_filter.mp hp).2
    have n : (T.image p).card = T.card := card_image_of_injective _ p.injective
    have sub : Uᶜ ⊆ T.image p := fun i hi =>
      (mem_union.mp (cov.ge (mem_univ i))).resolve_right (mem_compl.mp hi)
    have k := card_le_card sub
    rw [card_compl,show Fintype.card C = 4 from Fintype.card_fin 4] at k
    refine ⟨by omega,(eq_of_subset_of_card_le sub ?_).symm⟩
    rw [card_compl,show Fintype.card C = 4 from Fintype.card_fin 4]
    omega
  rcases (spoiled T U).eq_empty_or_nonempty with h|⟨p,hp⟩
  · simp [h]
  have le := card_le_card (show spoiled T U ⊆ fiber T Uᶜ from
    fun i hi => mem_filter.mpr ⟨mem_univ _,(tight hi).2⟩)
  have bound := count T Uᶜ
  rw [(tight hp).1] at bound
  have : a ≤ 3 := by omega
  interval_cases a <;> norm_num [Nat.choose] at bound ⊢ <;> omega

private def clash (i j : C) : Finset P := univ.filter fun p => p i = j

private theorem edge_cost (i j : C) : (clash i j).card ≤ 6 := by
  have h := count {i} {j}
  rw [card_singleton, Nat.choose_one_right] at h
  have e : clash i j = fiber {i} {j} := by ext; simp [clash,fiber]
  rw [e]
  omega

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S A B X : Finset V}

omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem paint (h : ColOn G A 4) :
    ∃ c : V → C, ∀ u ∈ A, ∀ v ∈ A, G.Adj u v → c u ≠ c v := by
  obtain ⟨c,b,d⟩ := h
  refine ⟨fun i => ⟨c i % 4, Nat.mod_lt _ (by decide)⟩,?_⟩
  intro u hu v hv e eq
  have t : c u % 4 = c v % 4 := congrArg Fin.val eq
  rw [Nat.mod_eq_of_lt (b _ hu),Nat.mod_eq_of_lt (b _ hv)] at t
  exact d _ hu _ hv e t


private theorem align (h : CriticalOn G S) (cov : S = (A ∪ B) ∪ X)
    (ab : Disjoint A B) (out : Disjoint (A ∪ B) X)
    (ind : ∀ i ∈ X, ∀ j ∈ X, ¬ G.Adj i j)
    (f g : V → C)
    (left : ∀ i ∈ A, ∀ j ∈ A, G.Adj i j → f i ≠ f j)
    (right : ∀ i ∈ B, ∀ j ∈ B, G.Adj i j → g i ≠ g j) (p : P) :
    p ∈ (cutEdges G A B).biUnion (fun e => clash (f e.1) (g e.2)) ∪
      X.biUnion (fun x => spoiled ((anchors G A x).image f) ((anchors G B x).image g)) := by
  by_contra bad
  obtain ⟨edges,rows⟩ := not_or.mp (mt mem_union.mpr bad)
  let t (i : V) := if i ∈ A then p (f i) else g i
  have ta {i} (hi : i ∈ A) : t i = p (f i) := ite_eq_left hi
  have tb {i} (hi : i ∈ B) : t i = g i := ite_eq_right (disjoint_right.mp ab hi)
  have cross {i j} (hi : i ∈ A) (hj : j ∈ B) (e : G.Adj i j) : t i ≠ t j := by
    rw [ta hi,tb hj]
    intro eq
    exact edges (mem_biUnion.mpr ⟨(i,j),mem_cutEdges.mpr ⟨hi,hj,e⟩,
      mem_filter.mpr ⟨mem_univ _,eq⟩⟩)
  have ok {i j} (hi : i ∈ A ∪ B) (hj : j ∈ A ∪ B) (e : G.Adj i j) : t i ≠ t j := by
    rcases mem_union.mp hi with a|b <;> rcases mem_union.mp hj with c|d
    · rw [ta a,ta c]; exact p.injective.ne (left _ a _ c e)
    · exact cross a d e
    · exact (cross c b e.symm).symm
    rw [tb b,tb d]; exact right _ b _ d e
  have free (x : V) : ∃ k : C, x ∈ X → ∀ i ∈ A ∪ B, G.Adj x i → k ≠ t i := by
    by_cases hx : x ∈ X
    · by_contra! none
      apply rows
      refine mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem_univ _,eq_univ_of_forall ?_⟩⟩
      intro k
      obtain ⟨_,i,hi,e,rfl⟩ := none k
      rcases mem_union.mp hi with a|b
      · rw [ta a]
        exact mem_union_left _ (mem_image_of_mem _ (mem_image_of_mem f (mem_anchors.mpr ⟨a,e⟩)))
      rw [tb b]
      exact mem_union_right _ (mem_image_of_mem g (mem_anchors.mpr ⟨b,e⟩))
    exact ⟨0,fun m => (hx m).elim⟩
  choose k hk using free
  let c (i : V) := if i ∈ X then k i else t i
  apply h.bad
  refine ⟨fun i => (c i).val,fun i _ => (c i).isLt,?_⟩
  intro i hi j hj e eq
  have same : c i = c j := Fin.ext eq
  have fixed {u} (hu : u ∈ A ∪ B) : c u = t u := ite_eq_right (disjoint_left.mp out hu)
  have use {u} (hu : u ∈ X) : c u = k u := ite_eq_left hu
  rcases mem_union.mp (cov.le hi) with a|b <;> rcases mem_union.mp (cov.le hj) with d|l
  · rw [fixed a,fixed d] at same; exact ok a d e same
  · rw [fixed a,use l] at same; exact hk j l i a e.symm same.symm
  · rw [use b,fixed d] at same; exact hk i b j d e same
  exact ind i b j l e

/-- A balanced low costs two thirds of an edge in the permutation count. -/
theorem weighted (h : CriticalOn G S) (cov : S = (A ∪ B) ∪ X)
    (ab : Disjoint A B) (out : Disjoint (A ∪ B) X)
    (a : A.Nonempty) (b : B.Nonempty)
    (ind : ∀ i ∈ X, ∀ j ∈ X, ¬ G.Adj i j)
    (low : ∀ x ∈ X, degIn G S x = 4)
    (split : ∀ x ∈ X, 0 < degIn G A x ∧ 0 < degIn G B x) :
    12 + (X.filter (fun x => degIn G A x = 2)).card ≤ 3 * (crossing G A B + X.card) := by
  have sub : A ∪ B ⊆ S := subset_union_left.trans cov.ge
  have proper {U W : Finset V} (s : U ⊆ S) (r : W ⊆ S) (d : Disjoint U W)
      (w : W.Nonempty) : U ⊂ S := by
    obtain ⟨j,hj⟩ := w
    exact (ssubset_iff_of_subset s).mpr ⟨j,r hj,disjoint_right.mp d hj⟩
  have l : A ⊆ S := subset_union_left.trans sub
  have r : B ⊆ S := subset_union_right.trans sub
  obtain ⟨f,hf⟩ := paint (h.colour_proper (proper l r ab b))
  obtain ⟨g,hg⟩ := paint (h.colour_proper (proper r l ab.symm a))
  let E := cutEdges G A B
  let F := fun e : V × V => clash (f e.1) (g e.2)
  let R := fun x => spoiled ((anchors G A x).image f) ((anchors G B x).image g)
  have all : (univ : Finset P) ⊆ E.biUnion F ∪ X.biUnion R :=
    fun p _ => align h cov ab out ind f g hf hg p
  have bound := (card_le_card all).trans ((card_union_le ..).trans
    (Nat.add_le_add card_biUnion_le card_biUnion_le))
  have ec := sum_le_sum (s := E) (fun i _ => edge_cost (f i.1) (g i.2))
  rw [sum_const,smul_eq_mul,show E.card = crossing G A B from card_cutEdges ..] at ec
  have row (x) (hx : x ∈ X) : (R x).card + 2 * (if degIn G A x = 2 then 1 else 0) ≤ 6 := by
    have z : degIn G X x = 0 := card_eq_zero.mpr (eq_empty_of_forall_notMem fun j hj =>
      ind x hx j (mem_anchors.mp hj).1 (mem_anchors.mp hj).2)
    have t := low x hx
    rw [cov,degIn_union out,degIn_union ab,z,add_zero] at t
    have k : (R x).card ≤ if degIn G A x = 2 then 4 else 6 :=
      cost card_image_le card_image_le t (split x hx).1 (split x hx).2
    split_ifs at * <;> omega
  have rc := sum_le_sum row
  rw [sum_add_distrib,← mul_sum,← card_filter,sum_const,smul_eq_mul] at rc
  rw [total] at bound
  change (∑ i ∈ E, (F i).card) ≤ _ at ec
  omega


/-- The two shores extend to an ordinary cut no larger than the mixed cut. -/
private def Completes (G : SimpleGraph V) [DecidableRel G.Adj] (S A B : Finset V) (n : ℕ) : Prop :=
  ∃ L R, A ⊆ L ∧ B ⊆ R ∧ S = L ∪ R ∧ Disjoint L R ∧ crossing G L R ≤ n

private theorem restore {A B X : Finset V} (h : CriticalOn G S) (cov : S = (A ∪ B) ∪ X)
    (ab : Disjoint A B) (out : Disjoint (A ∪ B) X)
    (a : A.Nonempty) (b : B.Nonempty) (low : ∀ x ∈ X, degIn G S x = 4)
    (small : crossing G A B + X.card ≤ 4) :
    Completes G S A B (crossing G A B + X.card) := by
  rcases X.eq_empty_or_nonempty with e|ne
  · subst X
    rw [union_empty] at cov
    exact ⟨A,B,Subset.rfl,Subset.rfl,cov,ab,by simp⟩
  have cheap : ∃ x ∈ X, degIn G A x ≤ 1 ∨ degIn G B x ≤ 1 := by
    by_contra! expensive
    have all (x) (hx : x ∈ X) : degIn G A x = 2 ∧ degIn G B x = 2 ∧ degIn G X x = 0 := by
      have t := low x hx
      rw [cov,degIn_union out,degIn_union ab] at t
      obtain ⟨_,_⟩ := expensive x hx
      omega
    have ind (i) (hi : i ∈ X) (j) (hj : j ∈ X) (e : G.Adj i j) : False := by
      have k : 0 < degIn G X i := card_pos.mpr ⟨j,mem_anchors.mpr ⟨hj,e⟩⟩
      exact (all i hi).2.2.not_gt k
    have bound := weighted h cov ab out a b ind low (fun i hi => by
      rw [(all i hi).1,(all i hi).2.1]; decide)
    rw [filter_true_of_mem (fun i hi => (all i hi).1)] at bound
    have := card_pos.mpr ne
    omega
  obtain ⟨x,hx,k⟩ := cheap
  have xn := disjoint_right.mp out hx
  simp only [mem_union,not_or] at xn
  have ct := card_erase_add_one hx
  have ls (v) (hv : v ∈ X.erase x) := low v (mem_erase.mp hv).2
  have d : Disjoint (insert x (A ∪ B)) (X.erase x) :=
    disjoint_insert_left.mpr ⟨notMem_erase _ _,out.mono_right (erase_subset ..)⟩
  have cv : S = insert x (A ∪ B) ∪ X.erase x := by
    rw [insert_union,← union_insert,insert_erase hx,cov]
  rcases k with l|r
  · have cost : crossing G A (insert x B) + (X.erase x).card ≤ crossing G A B + X.card := by
      unfold crossing; rw [sum_insert xn.2]; omega
    rw [← union_insert] at cv d
    obtain ⟨L,R,al,br,c,i,m⟩ := restore h cv (disjoint_insert_right.mpr ⟨xn.1,ab⟩)
      d a (insert_nonempty ..) ls (cost.trans small)
    exact ⟨L,R,al,(subset_insert ..).trans br,c,i,m.trans cost⟩
  · have cost : crossing G (insert x A) B + (X.erase x).card ≤ crossing G A B + X.card := by
      rw [crossing_comm G _ B,crossing_comm G A B]
      unfold crossing; rw [sum_insert xn.1]; omega
    rw [← insert_union] at cv d
    obtain ⟨L,R,al,br,c,i,m⟩ := restore h cv (disjoint_insert_left.mpr ⟨xn.2,ab⟩)
      d (insert_nonempty ..) b ls (cost.trans small)
    exact ⟨L,R,(subset_insert ..).trans al,br,c,i,m.trans cost⟩
termination_by X.card
decreasing_by all_goals exact card_erase_lt_of_mem hx

/-- Each deleted low pays for at most one edge, even when the lows are adjacent. -/
theorem mixed (h : CriticalOn G S) (cov : S = (A ∪ B) ∪ X)
    (ab : Disjoint A B) (out : Disjoint (A ∪ B) X)
    (a : A.Nonempty) (b : B.Nonempty) (low : ∀ x ∈ X, degIn G S x = 4) :
    4 ≤ crossing G A B + X.card := by
  by_contra! lt
  obtain ⟨_,_,l,r,c,d,k⟩ := restore h cov ab out a b low lt.le
  exact lt.not_ge ((h.cut_lower c d (a.mono l) (b.mono r)).trans k)

/-- At equality we recover an ordinary four-cut with its colour dichotomy. -/
theorem tight (h : CriticalOn G S) (cov : S = (A ∪ B) ∪ X)
    (ab : Disjoint A B) (out : Disjoint (A ∪ B) X)
    (a : A.Nonempty) (b : B.Nonempty) (low : ∀ x ∈ X, degIn G S x = 4)
    (eq : crossing G A B + X.card = 4) :
    ∃ L R, A ⊆ L ∧ B ⊆ R ∧ S = L ∪ R ∧ Disjoint L R ∧ crossing G L R = 4 ∧
      ((MonoEnds G L R ∧ RainbowEnds G R L) ∨ (MonoEnds G R L ∧ RainbowEnds G L R)) := by
  obtain ⟨L,R,l,r,c,d,k⟩ := restore h cov ab out a b low eq.le
  have f := le_antisymm (k.trans eq.le) (h.cut_lower c d (a.mono l) (b.mono r))
  exact ⟨L,R,l,r,c,d,f,h.four_cut c f d (a.mono l) (b.mono r)⟩

end ThreeEdges.LowCuts
