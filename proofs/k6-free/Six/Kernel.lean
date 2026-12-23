import BK9.Brooks
import Mathlib.Combinatorics.Hall.Basic

/-! # The crossing inequality for four-critical graphs

Adapted from the Hall and kernel proofs in proofs/bk9-core/Proof
(DensityArithmetic, CriticalCut, CrossingHall, KernelExistence, KernelColour,
CrossingOrientation and KernelBound). This specializes the independent-side
argument to degrees three and four.
-/
namespace BK9.Six
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S A B : Finset V}

/-- The number of edges between disjoint sets, counted from the second set. -/
def crossing (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :=
  ∑ v ∈ T, degIn G S v

omit [DecidableEq V] in
theorem crossing_comm (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    crossing G S T = crossing G T S := by
  simp only [crossing, degIn, anchors, card_filter]
  rw [sum_comm]
  exact sum_congr rfl (fun x _ => sum_congr rfl (fun y _ =>
    if_congr (G.adj_comm y x) rfl rfl))

/-- Oriented from A to B. -/
def cutEdges (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :=
  (A ×ˢ B).filter (fun p => G.Adj p.1 p.2)

omit [DecidableEq V] in
theorem mem_cutEdges {e : V × V} :
    e ∈ cutEdges G A B ↔ e.1 ∈ A ∧ e.2 ∈ B ∧ G.Adj e.1 e.2 := by
  simp only [cutEdges, mem_filter, mem_product, and_assoc]

omit [DecidableEq V] in
theorem card_cutEdges (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    (cutEdges G A B).card = crossing G A B := by
  rw [crossing_comm, cutEdges, card_filter, sum_product]
  simp only [crossing, degIn, anchors, card_filter]

end BK9.Six

/-! # Distinct incoming edges in a minimal violation of the crossing bound -/

namespace BK9.Six
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A B : Finset V}

structure CrossingExcess (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) : Prop where
  positive : 0 < A.card + B.card
  excess : A.card + 2 * B.card ≤ crossing G A B
  proper : ∀ U ⊆ A, ∀ W ⊆ B, U.card + W.card < A.card + B.card →
    crossing G U W ≤ U.card + 2 * W.card

namespace CrossingExcess

omit [DecidableEq V] in
theorem minimum (pos : 0 < A.card + B.card) (excess : A.card + 2 * B.card ≤ crossing G A B) :
    ∃ U ⊆ A, ∃ W ⊆ B, CrossingExcess G U W := by
  let P (q : Finset V × Finset V) :=
    0 < q.1.card + q.2.card ∧ q.1.card + 2 * q.2.card ≤ crossing G q.1 q.2
  obtain ⟨⟨U,W⟩,hw,best⟩ := exists_min_image ((A.powerset ×ˢ B.powerset).filter P)
    (fun q => q.1.card + q.2.card)
    ⟨(A,B),mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr Subset.rfl,
      mem_powerset.mpr Subset.rfl⟩,pos,excess⟩⟩
  obtain ⟨hu,hw'⟩ := mem_product.mp (mem_filter.mp hw).1
  have ua := mem_powerset.mp hu
  have wb := mem_powerset.mp hw'
  refine ⟨U,ua,W,wb,(mem_filter.mp hw).2.1,(mem_filter.mp hw).2.2,?_⟩
  intro X hx Y hy smaller
  by_contra! fail
  have pos : 0 < X.card + Y.card := by
    by_contra! zero
    have : Y = ∅ := card_eq_zero.mp (by omega)
    simp [this,crossing] at fail
  exact smaller.not_ge (best (X,Y) (mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_powerset.mpr (hx.trans ua),mem_powerset.mpr (hy.trans wb)⟩,pos,fail.le⟩))

/-- Each vertex of A asks once, each vertex of B twice. -/
def requests (A B : Finset V) : Finset (V × Bool) :=
  (A ×ˢ {false}) ∪ (B ×ˢ {false,true})

def options (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) (i : V × Bool) :=
  (cutEdges G A B).filter (fun e => i.1 = e.1 ∨ i.1 = e.2)

theorem hall (m : CrossingExcess G A B) (U : Finset (V × Bool)) (sub : U ⊆ requests A B) :
    U.card ≤ (U.biUnion (options G A B)).card := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
  · simp
  let W := U.image Prod.fst
  have incl : U ⊆ requests (A ∩ W) (B ∩ W) := by
    intro j hj
    have w : j.1 ∈ W := mem_image_of_mem _ hj
    rcases mem_union.mp (sub hj) with l | r
    · obtain ⟨a,t⟩ := mem_product.mp l
      exact mem_union_left _ (mem_product.mpr ⟨mem_inter.mpr ⟨a,w⟩,t⟩)
    · obtain ⟨b,t⟩ := mem_product.mp r
      exact mem_union_right _ (mem_product.mpr ⟨mem_inter.mpr ⟨b,w⟩,t⟩)
  have upper := (card_le_card incl).trans (card_union_le _ _)
  rw [card_product, card_product, card_singleton, card_pair (by decide : false ≠ true)] at upper
  have enough : (A \ W).card + (B \ W).card < A.card + B.card := by
    have := card_sdiff_add_card_inter A W
    have := card_sdiff_add_card_inter B W
    have := card_pos.mpr (show U.Nonempty from ⟨_,hi⟩)
    omega
  have smaller := m.proper _ sdiff_subset _ sdiff_subset enough
  have cover : cutEdges G A B ⊆ U.biUnion (options G A B) ∪ cutEdges G (A \ W) (B \ W) := by
    intro e he
    obtain ⟨a,b,g⟩ := mem_cutEdges.mp he
    by_cases l : e.1 ∈ W
    · obtain ⟨j,hj,eq⟩ := mem_image.mp l
      exact mem_union_left _ (mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨he,.inl eq⟩⟩)
    by_cases r : e.2 ∈ W
    · obtain ⟨j,hj,eq⟩ := mem_image.mp r
      exact mem_union_left _ (mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨he,.inr eq⟩⟩)
    exact mem_union_right _ (mem_cutEdges.mpr ⟨mem_sdiff.mpr ⟨a,l⟩,mem_sdiff.mpr ⟨b,r⟩,g⟩)
  have count := (card_le_card cover).trans (card_union_le _ _)
  rw [card_cutEdges,card_cutEdges] at count
  have := card_sdiff_add_card_inter A W
  have := card_sdiff_add_card_inter B W
  have := m.excess
  omega

theorem select (m : CrossingExcess G A B) :
    ∃ f : V × Bool → V × V, Set.InjOn f ↑(requests A B) ∧
      ∀ i ∈ requests A B, f i ∈ options G A B i := by
  let J := requests A B
  let opt (i : {j // j ∈ J}) := options G A B i.val
  obtain ⟨f,inj,mem⟩ := (all_card_le_biUnion_card_iff_exists_injective opt).mp (by
    intro T
    let P := Function.Embedding.subtype (fun j => j ∈ J)
    have inc : T.map P ⊆ J := by
      intro j hj
      obtain ⟨i,_,rfl⟩ := mem_map.mp hj
      exact i.property
    have le := m.hall _ inc
    rw [card_map] at le
    apply le.trans
    apply card_le_card
    intro e he
    obtain ⟨j,hj,g⟩ := mem_biUnion.mp he
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hj
    exact mem_biUnion.mpr ⟨i,hi,g⟩)
  refine ⟨fun i => if hi : i ∈ J then f ⟨i,hi⟩ else (i.1,i.1), ?_, ?_⟩
  · intro i hi j hj eq
    simp only [J,mem_coe.mp hi, mem_coe.mp hj, dite_true] at eq
    exact congrArg Subtype.val (inj eq)
  · intro i hi
    simp only [J,hi,dite_true]
    exact mem _

end CrossingExcess
end BK9.Six

/-! # Existence of kernels with one independent part

Edges may be directed both ways. All edges inside B are bidirected. Among
independent sets dominating the A vertices, maximize the number in B.
An undominated B vertex could then be added, expelling only A vertices
which point to it. The argument works on every induced subset.
-/

namespace BK9.Six
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {A B D : Finset V}
    {R : V → V → Prop}

structure KernelOrientation (G : SimpleGraph V) (A B : Finset V) (R : V → V → Prop) : Prop where
  independent : ∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b
  adjacent : ∀ u v, R u v → G.Adj u v
  oriented : ∀ u v, G.Adj u v → R u v ∨ R v u
  bidirected : ∀ u ∈ B, ∀ v ∈ B, G.Adj u v → R u v

structure KernelOn (G : SimpleGraph V) (D K : Finset V) (R : V → V → Prop) : Prop where
  sub : K ⊆ D
  independent : ∀ u ∈ K, ∀ v ∈ K, ¬ G.Adj u v
  dominates : ∀ u ∈ D, u ∉ K → ∃ v ∈ K, R u v

omit [DecidableEq V] in
theorem KernelOn.nonempty {K : Finset V} (k : KernelOn G D K R) (ne : D.Nonempty) :
    K.Nonempty := by
  obtain ⟨v,hv⟩ := ne
  by_cases inside : v ∈ K
  · exact ⟨_,inside⟩
  obtain ⟨u,hu,_⟩ := k.dominates v hv inside
  exact ⟨_,hu⟩

theorem KernelOrientation.kernel (o : KernelOrientation G A B R) (sub : D ⊆ A ∪ B) :
    ∃ K, KernelOn G D K R := by
  classical
  let good (K : Finset V) := K ⊆ D ∧ (∀ i ∈ K, ∀ j ∈ K, ¬ G.Adj i j) ∧
    (∀ a ∈ D, a ∈ A → a ∉ K → ∃ b ∈ K, R a b)
  have start : good (D ∩ A) :=
    ⟨inter_subset_left, fun i hi j hj => o.independent i (mem_inter.mp hi).2 j (mem_inter.mp hj).2,
      fun _ hd ha out => (out (mem_inter.mpr ⟨hd,ha⟩)).elim⟩
  obtain ⟨K,hk,maximal⟩ := exists_max_image (D.powerset.filter good) (fun K => (K ∩ B).card)
    ⟨_, mem_filter.mpr ⟨mem_powerset.mpr start.1, start⟩⟩
  obtain ⟨kd,ind,dom⟩ := (mem_filter.mp hk).2
  refine ⟨K,kd,ind,?_⟩
  intro u hu out
  by_contra miss
  have ub := (mem_union.mp (sub hu)).resolve_left fun ha => miss (dom u hu ha out)
  have retain (v) (hv : v ∈ K) (vb : v ∈ B) : ¬ G.Adj u v :=
    fun e => miss ⟨_,hv,o.bidirected u ub v vb e⟩
  let I := K.filter (fun v => ¬ G.Adj u v)
  have ig : good (insert u I) := by
    refine ⟨insert_subset hu ((filter_subset ..).trans kd), ?_, ?_⟩
    · intro i hi j hj
      rcases mem_insert.mp hi with rfl | li <;> rcases mem_insert.mp hj with rfl | lj
      · exact fun e => e.ne rfl
      · exact (mem_filter.mp lj).2
      · exact fun e => (mem_filter.mp li).2 e.symm
      · exact ind _ (mem_filter.mp li).1 _ (mem_filter.mp lj).1
    · intro a hd ha gone
      by_cases mem : a ∈ K
      · have e : G.Adj u a := by
          by_contra no
          exact gone (mem_insert_of_mem (mem_filter.mpr ⟨mem,no⟩))
        exact ⟨u,mem_insert_self ..,(o.oriented _ _ e).resolve_left (fun r => miss ⟨_,mem,r⟩)⟩
      · obtain ⟨b,hb,r⟩ := dom a hd ha mem
        have bb := (mem_union.mp (sub (kd hb))).resolve_left
          fun ba => o.independent a ha b ba (o.adjacent _ _ r)
        exact ⟨b,mem_insert_of_mem (mem_filter.mpr ⟨hb,retain _ hb bb⟩),r⟩
  have lt : K ∩ B ⊂ insert u I ∩ B := by
    constructor
    · intro v hv
      obtain ⟨hk,hb⟩ := mem_inter.mp hv
      exact mem_inter.mpr ⟨mem_insert_of_mem (mem_filter.mpr ⟨hk,retain _ hk hb⟩),hb⟩
    · intro inc
      exact out (mem_inter.mp (inc (mem_inter.mpr ⟨mem_insert_self ..,ub⟩))).1
  exact (card_lt_card lt).not_ge
    (maximal _ (mem_filter.mpr ⟨mem_powerset.mpr ig.1,ig⟩))

end BK9.Six

/-! # A kernel on every induced subset gives list-colourability -/

namespace BK9.Six
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {A B D : Finset V}
    {R : V → V → Prop} [DecidableRel R] {L : V → Finset ℕ}

/-- If a vertex loses a list colour it also loses an outgoing neighbour. -/
theorem KernelOrientation.list_col (o : KernelOrientation G A B R) (sub : D ⊆ A ∪ B)
    (large : ∀ v ∈ D, (D.filter (R v)).card < (L v).card) : ListCol G D L := by
  induction D using Finset.strongInductionOn generalizing L with
  | _ D ih =>
    rcases D.eq_empty_or_nonempty with rfl | ⟨u,hu⟩
    · exact ⟨fun _ => 0,by simp,by simp⟩
    obtain ⟨t,ht⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) (large _ hu))
    let W := D.filter fun v => t ∈ L v
    obtain ⟨K,k⟩ := o.kernel (show W ⊆ A ∪ B from (filter_subset ..).trans sub)
    obtain ⟨w,hw⟩ := k.nonempty ⟨u,mem_filter.mpr ⟨hu,ht⟩⟩
    have smaller : D \ K ⊂ D :=
      ⟨sdiff_subset,fun inc => (mem_sdiff.mp (inc (mem_filter.mp (k.sub hw)).1)).2 hw⟩
    have next : ∀ v ∈ D \ K, ((D \ K).filter (R v)).card < ((L v).erase t).card := by
      intro v hv
      obtain ⟨vd,vk⟩ := mem_sdiff.mp hv
      have lt := large _ vd
      have inc : (D \ K).filter (R v) ⊆ D.filter (R v) := filter_subset_filter _ sdiff_subset
      by_cases allowed : t ∈ L v
      · obtain ⟨a,ha,r⟩ := k.dominates v (mem_filter.mpr ⟨vd,allowed⟩) vk
        have drop : (D \ K).filter (R v) ⊂ D.filter (R v) := by
          refine ⟨inc, ?_⟩
          intro back
          have mem := back (mem_filter.mpr ⟨(mem_filter.mp (k.sub ha)).1,r⟩)
          exact (mem_sdiff.mp (mem_filter.mp mem).1).2 ha
        rw [card_erase_of_mem allowed]
        have := card_lt_card drop
        omega
      · rw [erase_eq_of_notMem allowed]
        exact lt_of_le_of_lt (card_le_card inc) lt
    obtain ⟨c,bound,valid⟩ := ih _ smaller (smaller.1.trans sub) next
    have diff (v) (vd : v ∈ D) (vk : v ∉ K) : c v ≠ t :=
      (mem_erase.mp (bound _ (mem_sdiff.mpr ⟨vd,vk⟩))).1
    refine ⟨fun v => if v ∈ K then t else c v, ?_, ?_⟩
    · intro v hv
      dsimp only
      split
      · exact (mem_filter.mp (k.sub (by assumption))).2
      · exact (mem_erase.mp (bound _ (mem_sdiff.mpr ⟨hv,by assumption⟩))).2
    · intro a ha b hb e
      by_cases ak : a ∈ K <;> by_cases bk : b ∈ K <;> simp only [ak,bk,↓reduceIte]
      · exact (k.independent _ ak _ bk e).elim
      · exact (diff _ hb bk).symm
      · exact diff _ ha ak
      · exact valid _ (mem_sdiff.mpr ⟨ha,ak⟩) _ (mem_sdiff.mpr ⟨hb,bk⟩) e

end BK9.Six

/-! # Orient the assigned crossing edges towards their recipients

Unassigned edges retain both directions. Consequently each vertex loses
exactly the required number of outgoing neighbours or more.
-/

namespace BK9.Six.CrossingExcess
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A B : Finset V} {f : V × Bool → V × V} {u v : V}

/-- Each selected edge points only towards the vertex that requested it. -/
def incoming (A B : Finset V) (f : V × Bool → V × V) (u v : V) : Prop :=
  (u ∈ A ∧ v ∈ B ∧ f (u,false) = (u,v)) ∨
  (u ∈ B ∧ v ∈ A ∧ ∃ i, f (u,i) = (v,u))

def arc (G : SimpleGraph V) (A B : Finset V) (f : V × Bool → V × V) (u v : V) : Prop :=
  G.Adj u v ∧ ¬ incoming A B f u v

omit [DecidableRel G.Adj] in
theorem orientation (dis : Disjoint A B)
    (ind : (∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b) ∨ (∀ a ∈ B, ∀ b ∈ B, ¬ G.Adj a b))
    (inj : Set.InjOn f ↑(requests A B)) :
    ∃ X Y, A ∪ B = X ∪ Y ∧ KernelOrientation G X Y (arc G A B f) := by
  have left (a) (ha : a ∈ A) : (a,false) ∈ requests A B := by simp [requests,ha]
  have right (b) (hb : b ∈ B) (i : Bool) : (b,i) ∈ requests A B := by
    cases i <;> simp [requests,hb]
  have oriented : ∀ a b, G.Adj a b → arc G A B f a b ∨ arc G A B f b a := by
    intro a b e
    by_cases ab : incoming A B f a b
    · right
      refine ⟨e.symm, ?_⟩
      rintro (⟨ba,ab',eq⟩ | ⟨bb,aa,i,eq⟩) <;>
        rcases ab with ⟨ha,hb,m⟩ | ⟨ha,hb,j,m⟩
      · exact disjoint_left.mp dis ha ab'
      · exact e.ne (congrArg Prod.fst (inj (right a ha j) (left b ba) (m.trans eq.symm)))
      · exact e.ne (congrArg Prod.fst (inj (left a ha) (right b bb i) (m.trans eq.symm)))
      · exact disjoint_left.mp dis aa ha
    · exact .inl ⟨e,ab⟩
  rcases ind with leftInd | rightInd
  · refine ⟨A,B,rfl,leftInd,fun _ _ r => r.1,oriented,?_⟩
    intro a ha b hb e
    refine ⟨e, ?_⟩
    rintro (⟨aa,_,_⟩ | ⟨_,ba,_⟩)
    · exact disjoint_left.mp dis aa ha
    · exact disjoint_left.mp dis ba hb

  · refine ⟨B,A,union_comm ..,rightInd,fun _ _ r => r.1,oriented,?_⟩
    intro a ha b hb e
    refine ⟨e, ?_⟩
    rintro (⟨_,bb,_⟩ | ⟨ab,_,_⟩)
    · exact disjoint_left.mp dis hb bb
    · exact disjoint_left.mp dis ha ab

variable (dis : Disjoint A B)
    (pick : ∀ i ∈ requests A B, f i ∈ options G A B i)
include dis pick

theorem assigned_left (hu : u ∈ A) :
    ∃ v ∈ B, G.Adj u v ∧ ¬ arc G A B f u v := by
  obtain ⟨g,inc⟩ := mem_filter.mp (pick (u,false) (by simp [requests,hu]))
  generalize feq : f (u,false) = p at g inc
  obtain ⟨ha,hb,e⟩ := mem_cutEdges.mp g
  change u = p.1 ∨ u = p.2 at inc
  have eq : u = p.1 := inc.resolve_right fun a =>
    disjoint_left.mp dis hu (a.symm ▸ hb)
  refine ⟨_,hb,eq.symm ▸ e, fun r => r.2 (.inl ⟨hu,hb,?_⟩)⟩
  exact feq.trans (Prod.ext eq.symm rfl)

theorem assigned_right (hu : u ∈ B) (i : Bool) :
    ∃ v ∈ A, G.Adj u v ∧ ¬ arc G A B f u v ∧ f (u,i) = (v,u) := by
  obtain ⟨g,inc⟩ := mem_filter.mp (pick (u,i) (by cases i <;> simp [requests,hu]))
  generalize efg : f (u,i) = p at g inc
  obtain ⟨ha,hb,e⟩ := mem_cutEdges.mp g
  change u = p.1 ∨ u = p.2 at inc
  have eq : u = p.2 := inc.resolve_left fun a =>
    disjoint_left.mp dis (a.symm ▸ ha) hu
  have feq : f (u,i) = (p.1,u) := efg.trans (Prod.ext rfl eq.symm)
  exact ⟨_,ha,eq.symm ▸ e.symm,fun r => r.2 (.inr ⟨hu,ha,i,feq⟩),efg.symm.trans feq⟩

end BK9.Six.CrossingExcess

namespace BK9.Six
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S A B D : Finset V} {v : V}

namespace CrossingExcess

theorem lost {R : V → V → Prop} [DecidableRel R] (adj : ∀ a b, R a b → G.Adj a b)
    {T : Finset V} (sub : T ⊆ D) (miss : ∀ a ∈ T, G.Adj v a ∧ ¬ R v a) :
    (D.filter (R v)).card + T.card ≤ degIn G D v := by
  have dis : Disjoint (D.filter (R v)) T :=
    Finset.disjoint_left.mpr fun _ hu hv => (miss _ hv).2 (mem_filter.mp hu).2
  rw [← card_union_of_disjoint dis]
  apply card_le_card
  intro a ha
  rcases mem_union.mp ha with u | u
  · obtain ⟨ha,e⟩ := mem_filter.mp u
    exact mem_anchors.mpr ⟨ha,adj _ _ e⟩
  · exact mem_anchors.mpr ⟨sub u,(miss _ u).1⟩

theorem impossible (m : CrossingExcess G A B) (crit : Crit G 3 S)
    (asub : A ⊆ S) (bsub : B ⊆ S)
    (low : ∀ a ∈ A, degIn G S a = 3) (degree : ∀ b ∈ B, degIn G S b = 4)
    (ind : (∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b) ∨ (∀ a ∈ B, ∀ b ∈ B, ¬ G.Adj a b)) : False := by
  classical
  have dis : Disjoint A B := Finset.disjoint_left.mpr fun u ha hb => by
    have := low u ha
    have := degree u hb
    omega
  have sub := union_subset asub bsub
  have ne : (A ∪ B).Nonempty := by
    by_contra none
    have eq := not_nonempty_iff_eq_empty.mp none
    have := m.positive
    simp only [union_eq_empty] at eq
    simp [eq.1,eq.2] at this
  obtain ⟨f,inj,pick⟩ := m.select
  obtain ⟨X,Y,eq,o⟩ := orientation dis ind inj
  apply crit.no_choosable sub ne
  intro L large
  apply o.list_col (show A ∪ B ⊆ X ∪ Y from eq.subset)
  intro u hu
  have bound := large u hu
  have total : degIn G S u = degIn G (A ∪ B) u + degIn G (S \ (A ∪ B)) u := by
    rw [← degIn_union disjoint_sdiff, union_sdiff_of_subset sub]
  rcases mem_union.mp hu with ha | hb
  · obtain ⟨v,hv,e,r⟩ := assigned_left dis pick ha
    have miss : ∀ a ∈ ({v} : Finset V), G.Adj u a ∧ ¬ arc G A B f u a := by
      simpa using And.intro e r
    have drop := lost o.adjacent (singleton_subset_iff.mpr (mem_union_right A hv)) miss
    rw [card_singleton] at drop
    have := low _ ha
    omega
  · obtain ⟨v,hv,e,r,ev⟩ := assigned_right dis pick hb false
    obtain ⟨w,hw,g,s,ew⟩ := assigned_right dis pick hb true
    have vw : v ≠ w := by
      intro eq
      have same := inj (show (u,false) ∈ requests A B by simp [requests,hb])
        (show (u,true) ∈ requests A B by simp [requests,hb])
        (ev.trans (by rw [eq,ew]))
      simp at same
    have pair : ({v,w} : Finset V) ⊆ A ∪ B :=
      insert_subset (mem_union_left _ hv) (singleton_subset_iff.mpr (mem_union_left _ hw))
    have miss : ∀ a ∈ ({v,w} : Finset V), G.Adj u a ∧ ¬ arc G A B f u a := by
      simp [e,r,g,s]
    have drop := lost o.adjacent pair miss
    rw [card_pair vw] at drop
    have := degree _ hb
    omega

end CrossingExcess

/-- The independent set inequality in the form needed after suppression. -/
theorem crossing_strict (crit : Crit G 3 S) (asub : A ⊆ S) (bsub : B ⊆ S)
    (low : ∀ a ∈ A, degIn G S a = 3) (degree : ∀ b ∈ B, degIn G S b = 4)
    (ind : (∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b) ∨ (∀ a ∈ B, ∀ b ∈ B, ¬ G.Adj a b))
    (pos : 0 < A.card + B.card) :
    crossing G A B < A.card + 2 * B.card := by
  by_contra! fail
  obtain ⟨U,ua,W,wb,m⟩ := CrossingExcess.minimum pos fail
  apply m.impossible crit (ua.trans asub) (wb.trans bsub) (fun _ hu => low _ (ua hu))
    (fun _ hw => degree _ (wb hw))
  exact ind.imp (fun h _ hu _ hv => h _ (ua hu) _ (ua hv))
    (fun h _ hu _ hv => h _ (wb hu) _ (wb hv))

end BK9.Six
