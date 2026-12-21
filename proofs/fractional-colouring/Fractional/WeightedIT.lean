import Fractional.Classes

/-! # Integer weighted independent transversals at block size four

The potential counts the total deficit from the maximum weight in
each class. Apply the constellation lemma to the maximizers. In the
obstruction case decrease every weight by the number of neighbours
in the dominating set. The total loss is at most four times the number
of leaves, while the class maxima decrease in strictly more classes
than there are leaves. Thus the potential drops. On returning, exchanges
ensure that the transversal recovers at least one incidence per leaf.

Adapted from the weight reduction of FindWeightIT in §2 of
arXiv:1907.00033, using an exact constellation at the boundary.
-/

open Finset
namespace FractionalNine.IT

variable {ι V : Type} [DecidableEq ι] [DecidableEq V]

namespace Reduction

def topValue (w : V → ℤ) (S : Finset V) : ℤ :=
  if h : S.Nonempty then S.sup' h w else 0

def tops (w : V → ℤ) (C : ι → Finset V) (i : ι) : Finset V :=
  (C i).filter (fun v => w v = topValue w (C i))

def deficit (I : Finset ι) (C : ι → Finset V) (w : V → ℤ) : ℕ :=
  (4 * ∑ i ∈ I, topValue w (C i) - ∑ v ∈ I.biUnion C, w v).toNat

variable {I : Finset ι} {C : ι → Finset V} {w : V → ℤ}

omit [DecidableEq V] in
lemma le_top (w : V → ℤ) {S : Finset V} {v : V} (hv : v ∈ S) : w v ≤ topValue w S := by
  rw [topValue, dite_eq_left (show S.Nonempty from ⟨v,hv⟩)]
  exact le_sup' _ hv

omit [DecidableEq ι] [DecidableEq V] in
lemma top_exists (w : V → ℤ) {i : ι} (h : (C i).Nonempty) : (tops w C i).Nonempty := by
  obtain ⟨v, hv, hmax⟩ := exists_mem_eq_sup' h w
  exact ⟨v, mem_filter.mpr ⟨hv, by rw [topValue, dite_eq_left h, hmax]⟩⟩

omit [DecidableEq ι] in
lemma sum_bound (size : ∀ i ∈ I, (C i).card = 4)
    (disj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (C i) (C j)) (w : V → ℤ) :
    ∑ v ∈ I.biUnion C, w v ≤ 4 * ∑ i ∈ I, topValue w (C i) := by
  have pair : (I : Set ι).PairwiseDisjoint C := fun i hi j hj h => disj i hi j hj h
  rw [sum_biUnion pair, mul_sum]
  refine sum_le_sum fun i hi => ?_
  have h := sum_le_card_nsmul (C i) w (topValue w (C i)) (fun _ hv => le_top w hv)
  simpa [size i hi, nsmul_eq_mul] using h

variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [DecidableEq ι] [Fintype V] [DecidableRel G.Adj] in
lemma top_solution {T : Finset V} (it : IsIT G I (tops w C) T)
    (size : ∀ i ∈ I, (C i).card = 4)
    (disj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (C i) (C j)) :
    IsIT G I C T ∧ ∑ v ∈ I.biUnion C, w v ≤ 4 * ∑ v ∈ T, w v := by
  have sub : T ⊆ I.biUnion C := it.1.trans (biUnion_mono (fun _ _ => filter_subset _ _))
  have eq : ∀ i ∈ I, T ∩ C i = T ∩ tops w C i := by
    intro i hi
    apply Subset.antisymm _ (inter_subset_inter Subset.rfl (filter_subset _ _))
    intro v hv
    obtain ⟨a,b⟩ := mem_inter.mp hv
    obtain ⟨j,hj,hm⟩ := mem_biUnion.mp (it.1 a)
    have same : i = j := by_contra fun ne => disjoint_left.mp (disj i hi j hj ne)
      b (mem_filter.mp hm).1
    subst j
    exact mem_inter.mpr ⟨a, hm⟩
  refine ⟨⟨sub, it.2.1, fun i hi => by rw [eq i hi, it.2.2 i hi]⟩, ?_⟩
  have un : I.biUnion (fun i => T ∩ C i) = T := by
    ext v
    simp only [mem_biUnion, mem_inter]
    constructor
    · rintro ⟨_, _, h, _⟩; exact h
    · intro h
      obtain ⟨i,hi,hv⟩ := mem_biUnion.mp (sub h)
      exact ⟨i,hi,h,hv⟩
  have pair : (I : Set ι).PairwiseDisjoint (fun i => T ∩ C i) := fun i hi j hj h =>
    (disj i hi j hj h).mono inter_subset_right inter_subset_right
  have total : ∑ v ∈ T, w v = ∑ i ∈ I, topValue w (C i) := by
    calc
      _ = ∑ v ∈ I.biUnion (fun i => T ∩ C i), w v := by rw [un]
      _ = _ := by
        rw [sum_biUnion pair]
        refine sum_congr rfl fun i hi => ?_
        rw [eq i hi, sum_congr (s₁ := T ∩ tops w C i) (f := w) rfl (g := fun _ => topValue w (C i))
          (fun v hv => (mem_filter.mp (mem_inter.mp hv).2).2)]
        simp [it.2.2 i hi]
  rw [total]
  exact sum_bound size disj w

def cost (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) (v : V) : ℤ :=
  ((G.neighborFinset v ∩ D).card : ℤ)

lemma cost_comm (G : SimpleGraph V) [DecidableRel G.Adj] (D T : Finset V) :
    ∑ v ∈ T, cost G D v = ∑ x ∈ D, cost G T x := by
  have h (A : Finset V) (v : V) :
      cost G A v = ∑ x ∈ A, if G.Adj v x then (1 : ℤ) else 0 := by
    have eq : G.neighborFinset v ∩ A = A.filter (G.Adj v) := by
      ext u
      simp [and_comm]
    rw [cost, eq, sum_boole]
  simp_rw [h]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun v _ => by simp only [G.adj_comm]

variable {D Y T : Finset V}

lemma cost_bound {A : Finset V} (deg : ∀ v ∈ A, G.degree v ≤ 2)
    (hd : D ⊆ A) (count : D.card ≤ 2 * Y.card) :
    ∑ v ∈ A, cost G D v ≤ 4 * (Y.card : ℤ) := by
  rw [cost_comm]
  have h : ∑ v ∈ D, cost G A v ≤ D.card • (2 : ℤ) := by
    apply sum_le_card_nsmul
    intro v hv
    have h := card_le_card (inter_subset_left (s₁ := G.neighborFinset v) (s₂ := A))
    rw [G.card_neighborFinset_eq_degree] at h
    have := deg v (hd hv)
    unfold cost
    omega
  rw [nsmul_eq_mul] at h
  omega

lemma cost_lower (sub : Y ⊆ D)
    (leaf : ∀ y ∈ Y, (G.neighborFinset y ∩ D).card = 1)
    (stable : ∀ v ∈ Y, ∀ u ∈ Y, ¬ G.Adj v u)
    (touch : ∀ y ∈ Y, y ∉ T → ∃ v ∈ T, G.Adj y v) :
    (Y.card : ℤ) ≤ ∑ v ∈ T, cost G D v := by
  have h1 : ((T ∩ Y).card : ℤ) ≤ ∑ v ∈ T ∩ Y, cost G D v := by
    rw [sum_congr rfl (g := fun _ => (1 : ℤ)) (fun v hv => by
      simp [cost, leaf v (mem_inter.mp hv).2])]
    simp
  have h2 : ((Y \ T).card : ℤ) ≤ ∑ v ∈ T \ Y, cost G D v := by
    rw [cost_comm]
    have hm : Y \ T ⊆ D := sdiff_subset.trans sub
    calc
      _ = ∑ _ ∈ Y \ T, (1 : ℤ) := by simp
      _ ≤ ∑ y ∈ Y \ T, cost G (T \ Y) y := by
        apply sum_le_sum
        intro y hy
        obtain ⟨a,b⟩ := mem_sdiff.mp hy
        obtain ⟨v,hv,e⟩ := touch y a b
        have h : 0 < (G.neighborFinset y ∩ (T \ Y)).card := card_pos.mpr
          ⟨v, mem_inter.mpr ⟨(G.mem_neighborFinset y v).mpr e,
            mem_sdiff.mpr ⟨hv, fun k => stable y a v k e⟩⟩⟩
        unfold cost
        omega
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hm (fun _ _ _ => by simp [cost])
  have h3 := sum_inter_add_sum_sdiff T Y (cost G D)
  have h4 := card_inter_add_card_sdiff Y T
  rw [inter_comm] at h4
  omega

omit [DecidableEq ι] [Fintype V] [DecidableRel G.Adj] in
lemma exchange {x y : V} {i : ι}
    (disj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (C i) (C j))
    (it : IsIT G I C T) (hi : i ∈ I) (hx : x ∈ T ∩ C i) (hy : y ∈ C i)
    (clear : ∀ v ∈ T, ¬ G.Adj y v) :
    IsIT G I C (insert y (T.erase x)) := by
  refine ⟨insert_subset (mem_biUnion.mpr ⟨i,hi,hy⟩) ((erase_subset _ _).trans it.1), ?_, ?_⟩
  · intro u hu v hv h
    by_cases a : u = y
    · subst u
      have b := (mem_insert.mp hv).resolve_left h.ne'
      exact clear _ (mem_erase.mp b).2 h
    have c := (mem_erase.mp ((mem_insert.mp hu).resolve_left a)).2
    by_cases b : v = y
    · subst v; exact clear _ c h.symm
    exact it.2.1 _ c _ (mem_erase.mp ((mem_insert.mp hv).resolve_left b)).2 h
  · intro j hj
    by_cases e : i = j
    · subst j
      have eq : T ∩ C i = {x} := by
        apply Eq.symm
        apply eq_of_subset_of_card_le (singleton_subset_iff.mpr hx)
        rw [it.2.2 i hi,card_singleton]
      rw [insert_inter_of_mem hy,erase_inter,eq]
      simp
    · have hn : y ∉ C j := disjoint_left.mp (disj i hi j hj e) hy
      have hn' : x ∉ T ∩ C j := fun h => disjoint_left.mp (disj i hi j hj e)
        (mem_inter.mp hx).2 (mem_inter.mp h).2
      rw [insert_inter_of_notMem hn,erase_inter,erase_eq_of_notMem hn',it.2.2 j hj]

omit [DecidableEq ι] [DecidableRel G.Adj] in
lemma best_overlap (disj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (C i) (C j))
    (partialIT : ∀ i ∈ I, (Y ∩ C i).card ≤ 1)
    (heaviest : ∀ y ∈ Y, ∃ i ∈ I, y ∈ C i ∧ ∀ x ∈ C i, w x ≤ w y)
    (sol : ∃ T, IsIT G I C T ∧ ∑ v ∈ I.biUnion C, w v ≤ 4 * ∑ v ∈ T, w v) :
    ∃ T, IsIT G I C T ∧ (∑ v ∈ I.biUnion C, w v ≤ 4 * ∑ v ∈ T, w v) ∧
      ∀ y ∈ Y, y ∉ T → ∃ v ∈ T, G.Adj y v := by
  classical
  let F := univ.filter fun T : Finset V =>
    IsIT G I C T ∧ ∑ v ∈ I.biUnion C, w v ≤ 4 * ∑ v ∈ T, w v
  have h : F.Nonempty := by
    obtain ⟨T,hT⟩ := sol
    exact ⟨T,mem_filter.mpr ⟨mem_univ _,hT⟩⟩
  obtain ⟨T,hT,best⟩ := exists_max_image F (fun T => (T ∩ Y).card) h
  obtain ⟨it,lower⟩ := (mem_filter.mp hT).2
  refine ⟨T,it,lower,?_⟩
  intro y hy out
  by_contra! clear
  obtain ⟨i,hi,iy,high⟩ := heaviest y hy
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (T ∩ C i).card by rw [it.2.2 i hi]; decide)
  obtain ⟨tx,ix⟩ := mem_inter.mp hx
  have ny : y ∉ T.erase x := fun h => out (mem_erase.mp h).2
  have nx : x ∉ T ∩ Y := by
    intro h
    have eq := card_le_one.mp (partialIT i hi) x (mem_inter.mpr ⟨(mem_inter.mp h).2,ix⟩)
      y (mem_inter.mpr ⟨hy,iy⟩)
    exact out (eq ▸ tx)
  have hnew : insert y (T.erase x) ∈ F := by
    refine mem_filter.mpr ⟨mem_univ _,exchange disj it hi hx iy clear,?_⟩
    rw [sum_insert ny, sum_erase_eq_sub tx]
    have := high x ix
    omega
  have hbest := best _ hnew
  rw [insert_inter_of_mem hy, erase_inter, erase_eq_of_notMem nx,
    card_insert_of_notMem (fun h => out (mem_inter.mp h).1)] at hbest
  omega

variable {B : Finset ι}

lemma one_less (dom : ∀ v ∈ B.biUnion (tops w C), ∃ x ∈ D, G.Adj v x)
    (i : ι) (v : V) (hv : v ∈ C i) :
    w v - cost G D v ≤ topValue w (C i) - (if i ∈ B then 1 else 0) := by
  have le := le_top w hv
  have nn : 0 ≤ cost G D v := by simp [cost]
  by_cases h : i ∈ B
  · rw [ite_eq_left h]
    by_cases eq : w v = topValue w (C i)
    · obtain ⟨x,hx,adj⟩ := dom v (mem_biUnion.mpr ⟨i,h,mem_filter.mpr ⟨hv,eq⟩⟩)
      have pos : 0 < (G.neighborFinset v ∩ D).card := card_pos.mpr
        ⟨x, mem_inter.mpr ⟨(G.mem_neighborFinset v x).mpr adj,hx⟩⟩
      unfold cost
      omega
    omega
  rw [ite_eq_right h]
  omega

lemma top_sum_drop (ne : ∀ i ∈ I, (C i).Nonempty)
    (hb : B ⊆ I) (dom : ∀ v ∈ B.biUnion (tops w C), ∃ x ∈ D, G.Adj v x) :
    ∑ i ∈ I, topValue (fun v => w v - cost G D v) (C i) ≤
      (∑ i ∈ I, topValue w (C i)) - B.card := by
  have h : ∑ i ∈ I, topValue (fun v => w v - cost G D v) (C i) ≤
      ∑ i ∈ I, (topValue w (C i) - (if i ∈ B then 1 else 0)) := by
    apply sum_le_sum
    intro i hi
    rw [topValue,dite_eq_left (ne i hi)]
    exact sup'_le _ _ (one_less dom i)
  rwa [sum_sub_distrib,sum_boole,filter_mem_eq_inter,inter_eq_right.mpr hb] at h

end Reduction
open Reduction

theorem weightedIT [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (I : Finset ι) (C : ι → Finset V) (star : StarLemma G I)
    (size : ∀ i ∈ I, (C i).card = 4)
    (disj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (C i) (C j))
    (cross : ∀ i ∈ I, ∀ v ∈ C i, ∀ w ∈ C i, ¬ G.Adj v w)
    (deg : ∀ v ∈ I.biUnion C, G.degree v ≤ 2) (w : V → ℤ) :
    ∃ T, IsIT G I C T ∧ ∑ v ∈ I.biUnion C, w v ≤ 4 * ∑ v ∈ T, w v := by
  have ne : ∀ i ∈ I, (C i).Nonempty :=
    fun i hi => card_pos.mp (by rw [size i hi]; decide)
  induction w using (measure (deficit I C)).wf.induction with
  | h w ih =>
    have sub : ∀ i, tops w C i ⊆ C i := fun _ => filter_subset _ _
    rcases star (tops w C) (fun i hi => top_exists w (ne i hi))
      (fun i hi j hj h => (disj i hi j hj h).mono (sub i) (sub j))
      (fun i hi v hv u hu => cross i hi v (sub i hv) u (sub i hu)) with
      ⟨T, it⟩ | ⟨B,D,Y,hb,hd,hy,count,lt,dom,leaf,stab,partialIT⟩
    · exact ⟨T,top_solution it size disj⟩
    let w' := fun v => w v - cost G D v
    have hd' : D ⊆ I.biUnion C := by
      intro v hv
      obtain ⟨i,hi,hv⟩ := mem_biUnion.mp (hd hv)
      exact mem_biUnion.mpr ⟨i,hb hi,sub i hv⟩
    have loss := cost_bound deg hd' count
    have drop : deficit I C w' < deficit I C w := by
      have h := top_sum_drop ne hb dom
      change ∑ i ∈ I, topValue w' (C i) ≤ _ at h
      have hnn := sum_bound size disj w'
      have eq : ∑ v ∈ I.biUnion C, w' v =
          (∑ v ∈ I.biUnion C, w v) - ∑ v ∈ I.biUnion C, cost G D v :=
        sum_sub_distrib _ _
      unfold deficit
      omega
    have hpart : ∀ i ∈ I, (Y ∩ C i).card ≤ 1 := by
      intro i hi
      refine (card_le_card ?_).trans (partialIT i hi)
      intro v hv
      obtain ⟨vY,vC⟩ := mem_inter.mp hv
      obtain ⟨j,hj,m⟩ := mem_biUnion.mp (hd (hy vY))
      have eq : i = j := by_contra fun h => disjoint_left.mp (disj i hi j (hb hj) h)
        vC (sub j m)
      subst j
      exact mem_inter.mpr ⟨vY,m⟩
    have high : ∀ y ∈ Y, ∃ i ∈ I, y ∈ C i ∧ ∀ x ∈ C i, w' x ≤ w' y := by
      intro y yy
      obtain ⟨i,hi,hv⟩ := mem_biUnion.mp (hd (hy yy))
      refine ⟨i,hb hi,sub i hv,fun x hx => ?_⟩
      have h := one_less dom i x hx
      rw [ite_eq_left hi] at h
      have eq : w y = topValue w (C i) := (mem_filter.mp hv).2
      have costY : cost G D y = 1 := by simp [cost,leaf y yy]
      exact h.trans_eq (by unfold w'; rw [eq,costY])
    obtain ⟨T,it,h,touch⟩ := best_overlap disj hpart high (ih w' drop)
    have gain := cost_lower hy leaf stab touch
    refine ⟨T,it,?_⟩
    unfold w' at h
    rw [sum_sub_distrib,sum_sub_distrib] at h
    omega

end FractionalNine.IT
