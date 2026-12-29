import PairContact

/-! # Finding parity requests inside low components

Two vertices internal to the same two-connected piece have the same
palette in any obstruction. Cancel their shared contacts. Alternatively,
if that palette has size two, compare two pairs anywhere on the piece.
-/
namespace ThreeEdges.Rotate
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest
open ThreeEdges.Fours ThreeEdges.Cut ThreeEdges.Bits
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S H L D B X Y U : Finset V}

/-- Rows at vertices with no low neighbours outside B. -/
def inside (G : SimpleGraph V) [DecidableRel G.Adj] (D B : Finset V) :=
  B.filter fun v => anchors G (D \ B) v = ∅

theorem common (ls : L ⊆ lo G S) (comp : Component G L D)
    (sub : B ⊆ D) (conn : TwoConnOn G B) (pos : B.Nonempty)
    {c : V → Ink} (no : ¬ ListCol G D (residual G S L (num c))) :
    ∃ W, ∀ v ∈ inside G D B, (anchors G (S \ L) v).image c = W ∧
      Set.InjOn c ↑(anchors G (S \ L) v) := by
  let F := residual G S L (num c)
  have enough (v) (a : v ∈ D) : degIn G D v ≤ (F v).card := by
    rw [comp.degree a]
    exact residual_degree ls (num c) _ (comp.sub a)
  obtain ⟨f,r,p⟩ := listCol_sdiff comp.conn sub pos enough
  have bad : ¬ ListCol G B (left G D B F f) := fun k => no (glue r p k)
  obtain ⟨A,h⟩ := lists_equal conn pos
    (fun v a => card_left sub f (enough _ (sub a))) bad
  let conv := fun z : Ink => (code z).val
  refine ⟨univ.filter fun z => conv z ∈ range 4 \ A, fun v m => ?_⟩
  obtain ⟨a,e⟩ := mem_filter.mp m
  have eq : F v = A := by
    have k := (h v a).1
    simpa [GallaiForest.left,e] using k
  have inj : Function.Injective conv := fun _ _ k => code.injective (Fin.ext k)
  constructor
  · have bound : (anchors G (S \ L) v).image (num c) ⊆ range 4 :=
      image_subset_iff.mpr fun x _ => mem_range.mpr (code (c x)).isLt
    have E : range 4 \ A = ((anchors G (S \ L) v).image c).image conv := by
      rw [← eq,image_image]
      exact Finset.sdiff_sdiff_eq_self bound
    rw [E]
    ext z
    simp only [mem_filter,mem_univ,true_and,mem_image,inj.eq_iff,exists_eq_right]
  intro x ax y ay k
  by_contra ne
  have extra := residual_surplus (c := num c) ls (comp.sub (sub a))
    (fun h => ne (h ax ay (congrArg conv k)))
  rw [← comp.degree (sub a)] at extra
  exact no (listCol_of_surplus comp.conn enough (sub a) extra)

def diff (X Y : Finset V) := (X \ Y) ∪ (Y \ X)

theorem cancel_pair {c : V → Ink} (same : X.image c = Y.image c)
    (l : Set.InjOn c ↑X) (r : Set.InjOn c ↑Y) :
    ¬ OddAt (diff X Y) c := by
  have size (Z : Finset V) (inj : Set.InjOn c ↑Z) (a : Ink) :
      (Z.filter fun x => c x = a).card = if a ∈ Z.image c then 1 else 0 := by
    split
    next h =>
      obtain ⟨x,t,rfl⟩ := mem_image.mp h
      apply card_eq_one.mpr
      exact ⟨x,eq_singleton_iff_unique_mem.mpr ⟨mem_filter.mpr ⟨t,rfl⟩,fun y m =>
        inj (mem_filter.mp m).1 t (mem_filter.mp m).2⟩⟩
    next h =>
      apply card_eq_zero.mpr
      exact eq_empty_of_forall_notMem fun x k =>
        h (mem_image.mpr ⟨x,(mem_filter.mp k).1,(mem_filter.mp k).2⟩)
  rintro ⟨a,n⟩
  apply n
  let A := X.filter fun x => c x = a
  let B := Y.filter fun x => c x = a
  have eq : (diff X Y).filter (fun x => c x = a) = (A \ B) ∪ (B \ A) := by
    ext z
    by_cases h : c z = a <;> simp [A,B,diff,h]
  have d : Disjoint (A \ B) (B \ A) :=
    disjoint_left.mpr fun _ x y => (mem_sdiff.mp x).2 (mem_sdiff.mp y).1
  have k : A.card = B.card := by unfold A B;rw [size _ l,size _ r,same]
  have j := card_sdiff_add_card_inter A B
  have m := card_sdiff_add_card_inter B A
  rw [inter_comm] at m
  rw [eq,card_union_of_disjoint d]
  exact ⟨(A \ B).card,by omega⟩

theorem two_pairs {c : V → Ink} (small : (U.image c).card ≤ 2) (size : U.card = 4)
    (proper : Proper H (box G H) c) (sub : U ⊆ H)
    (pair : ∀ i ∈ U.image (box G H), (slice (box G H) U i).card = 2) :
    ¬OddAt U c := by
  let b := box G H
  have count (i) (h : i ∈ U.image b) :
      ((slice b U i).image c = U.image c) ∧ Set.InjOn c ↑(slice b U i) := by
    have inj : Set.InjOn c ↑(slice b U i) := by
      intro x a y k e
      obtain ⟨l,r⟩ := mem_filter.mp a
      obtain ⟨m,n⟩ := mem_filter.mp k
      exact Classical.byContradiction fun ne =>
        proper _ (sub l) _ (sub m) (r.trans n.symm) ne e
    refine ⟨eq_of_subset_of_card_le (image_mono c (filter_subset ..)) ?_,inj⟩
    rw [card_image_of_injOn inj]
    exact small.trans (pair _ h).ge
  have splits (f : V → ℕ) : ∑ i ∈ U.image b, ∑ x ∈ slice b U i, f x = ∑ x ∈ U, f x :=
    sum_fiberwise_of_maps_to (g := b) (fun x h => mem_image_of_mem _ h) f
  have t := splits (fun _ => 1)
  simp only [sum_const,smul_eq_mul,mul_one,size] at t
  rw [sum_congr rfl (fun i h => pair i h),sum_const,smul_eq_mul] at t
  have card : (U.image b).card = 2 := by change (U.image b).card * 2 = 4 at t;omega
  obtain ⟨i,j,n,e⟩ := card_eq_two.mp card
  have a := count i (e.symm ▸ mem_insert_self ..)
  have k := count j (e.symm ▸ mem_insert_of_mem (mem_singleton_self _))
  have no := cancel_pair (a.1.trans k.1.symm) a.2 k.2
  have eq : diff (slice b U i) (slice b U j) = U := by
    ext x
    by_cases h : x ∈ U
    · have hit : b x ∈ U.image b := mem_image_of_mem _ h
      rw [e,mem_insert,mem_singleton] at hit
      rcases hit with r|r <;> simp [diff,slice,h,r,n,n.symm]
    simp [diff,slice,h]
  rwa [eq] at no

def Paired (G : SimpleGraph V) [DecidableRel G.Adj] (H U : Finset V) :=
  U.Nonempty ∧ ∀ i ∈ U.image (box G H), (slice (box G H) U i).card = 2

/-- Two tests using only the uncoloured graph. -/
def Plan (G : SimpleGraph V) [DecidableRel G.Adj] (H D : Finset V) :=
  ∃ B ⊆ D, TwoConnOn G B ∧
    ((∃ i ∈ inside G D B, ∃ j ∈ inside G D B,
      Paired G H (diff (anchors G H i) (anchors G H j))) ∨
    (∃ i ∈ inside G D B, degIn G H i ≤ 2 ∧
      ∃ U ⊆ (inside G D B).biUnion (anchors G H), U.card = 4 ∧ Paired G H U))

theorem plan_demand (ls : L ⊆ lo G S) (comp : Component G L D)
    (p : Plan G (S \ L) D) : ∃ U, Demand G S L D U := by
  let H := S \ L
  obtain ⟨B,sub,conn,d|d⟩ := p
  all_goals
    have inc (i) (a : i ∈ inside G D B) : anchors G H i ⊆ ports G H D := by
      intro x k
      obtain ⟨xh,e⟩ := mem_anchors.mp k
      exact mem_filter.mpr ⟨xh,degIn_pos_iff.mpr ⟨i,sub (mem_filter.mp a).1,e.symm⟩⟩
  · obtain ⟨i,a,j,h,pos,pair⟩ := d
    refine ⟨_,union_subset (sdiff_subset.trans (inc _ a)) (sdiff_subset.trans (inc _ h)),
      pos,pair,fun c _ no => ?_⟩
    obtain ⟨W,k⟩ := common ls comp sub conn ⟨_,(mem_filter.mp a).1⟩ no
    exact cancel_pair ((k i a).1.trans (k j h).1.symm) (k i a).2 (k j h).2
  obtain ⟨i,a,small,U,us,size,pos,pair⟩ := d
  have t := us.trans (biUnion_subset.mpr inc)
  refine ⟨U,t,pos,pair,fun c proper no => ?_⟩
  obtain ⟨W,k⟩ := common ls comp sub conn ⟨_,(mem_filter.mp a).1⟩ no
  have le : W.card ≤ 2 := by
    rw [← (k i a).1]
    exact card_image_le.trans small
  have subset : U.image c ⊆ W := by
    intro x h
    obtain ⟨y,v,rfl⟩ := mem_image.mp h
    obtain ⟨j,b,m⟩ := mem_biUnion.mp (us v)
    rw [← (k j b).1]
    exact mem_image_of_mem _ m
  exact two_pairs ((card_le_card subset).trans le) size proper (t.trans (filter_subset ..)) pair

variable [Fintype V]

theorem colour_plans (ls : L ⊆ lo G S) (cap : ∀ x ∈ S, degIn G S x ≤ 5)
    (cl : Cluster G (S \ L)) (col : ColOn G (S \ L) 4)
    (plans : ∀ D, Component G L D → Plan G (S \ L) D) : ColOn G S 4 :=
  colour (ls.trans low_sub) cap cl col (fun D h => plan_demand ls h (plans D h))

theorem missing_plan (m : Core G S) (low : (lo G S).Nonempty) :
    ∃ D, Component G (lo G S) D ∧ ¬Plan G (hi G S) D := by
  classical
  obtain ⟨x,h⟩ := low
  obtain ⟨f,b,p⟩ := m.crit.crit.2 x (low_sub h)
  have inc : hi G S ⊆ S.erase x := by
    intro y a
    obtain ⟨w,n⟩ := mem_sdiff.mp a
    exact mem_erase.mpr ⟨by rintro rfl; contradiction,w⟩
  have col : ColOn G (hi G S) 4 :=
    ⟨f,fun _ a => b _ (inc a),fun _ a _ k => p _ (inc a) _ (inc k)⟩
  by_contra! plans
  exact m.crit.bad (colour_plans (L := lo G S) Subset.rfl m.degree
    (fun x a y k z t => m.cluster x y z (high m a) (high m k) (high m t)) col plans)

end ThreeEdges.Rotate
