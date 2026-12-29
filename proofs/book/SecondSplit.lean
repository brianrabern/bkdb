import MiddleSplit

/-! # Two bits for six contacts

Each trapped triple has at least two names. Reserve two units on
each of them. Four units suffice since whole triples are charged.
-/
namespace ThreeEdges.Forest
open Finset
open scoped Classical
variable {V T : Type} [DecidableEq V] {A : Finset T} {P : Finset (Finset V)}
  {U : T → Bag V} {b : V → Bool} {Q : Finset V}

def pairs (Q : Finset V) (b : V → Bool) :=
  (univ.image (group Q b)).filter fun W => W.card = 2

theorem mem_pairs {W : Finset V} :
    W ∈ pairs Q b ↔ (∃ i, group Q b i = W) ∧ W.card = 2 := by simp only [pairs,mem_filter,mem_image,mem_univ,true_and]

theorem pairs_disjoint (g : Data U A P) (b : V → Bool) :
    (↑(P.biUnion (fun Q => pairs Q b)) : Set (Finset V)).PairwiseDisjoint id := by
  apply refine_disjoint g.dis
  · intro D _ R h
    obtain ⟨i,rfl⟩ := (mem_pairs.mp h).1
    exact filter_subset ..
  intro D _ B u C v n
  obtain ⟨i,rfl⟩ := (mem_pairs.mp u).1
  obtain ⟨j,rfl⟩ := (mem_pairs.mp v).1
  exact Finset.disjoint_left.mpr fun x h k =>
    n (congrArg (group D b) ((mem_filter.mp h).2.symm.trans (mem_filter.mp k).2))

variable [Fintype V] [Nonempty V]

theorem Best.second (h : Best U A P b) (g : Data U A P)
    {E : Finset T} {F : Finset (Finset V)} (ea : E ⊆ even U A b) (fp : F ⊆ P)
    (small : ∀ Q ∈ F, Q.card = 2 → ∀ x ∈ Q, load U E x ≤ 2) :
    ∃ f : V → Bool, (∀ Q ∈ F, ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → b x = b y → f x ≠ f y) ∧
      ∀ t ∈ E, ∃ x ∈ (U t).s, ∃ y ∈ (U t).s, b x = b y ∧ f x ≠ f y := by
  classical
  let B := F.biUnion (fun Q => pairs Q b)
  let J := E.filter fun t => ∀ W ∈ B, ¬W ⊆ (U t).s
  have je : J ⊆ E := filter_subset ..
  have sub := je.trans ea
  have big (W) (w : W ∈ B) : W.card = 2 := by
    obtain ⟨_,_,u⟩ := mem_biUnion.mp w
    exact (mem_pairs.mp u).2
  have fit : Budget U J B b := by
    refine ⟨fun t a => g.six t (mem_filter.mp (sub a)).1,(pairs_disjoint g b).subset (by
        intro W r
        obtain ⟨Q,q,w⟩ := mem_biUnion.mp r
        exact mem_biUnion.mpr ⟨Q,fp q,w⟩),
      fun W w => (big W w).ge,?_⟩
    refine ⟨3,.inr rfl,?_,?_⟩
    · intro t a x _
      change 3 ∣ (U t).mass (group (U t).s b (b x))
      rw [(mem_filter.mp (sub a)).2]
    intro t a x _
    let X := group (U t).s b (b x)
    let w (y : V) := if y ∈ X then 2 else 0
    have count : 2 ≤ X.card := by
      have k : (U t).mass X = 3 := (mem_filter.mp (sub a)).2 _
      have bound := sum_le_sum (s := X) fun y _ => (U t).small y
      rw [sum_const,smul_eq_mul] at bound
      unfold Bag.mass at k
      omega
    refine ⟨w,?_,?_,?_⟩
    · change 7 ≤ 3 + ∑ y ∈ X, w y
      simp only [w,← sum_filter,filter_mem_eq_inter,inter_self,sum_const,smul_eq_mul]
      omega
    · intro y
      have k := (load_sub sub U y).trans (h.cap g y)
      unfold w;split <;> omega
    intro W r
    obtain ⟨Q,q,u⟩ := mem_biUnion.mp r
    obtain ⟨⟨i,rfl⟩,sz⟩ := mem_pairs.mp u
    have two (y) (v : y ∈ group Q b i) : load U J y ≤ 2 :=
      by
        by_cases l : 3 ≤ Q.card
        · exact (load_sub sub U y).trans (h.pair g (fp q) l i sz v)
        have z : (group Q b i).card ≤ Q.card := card_filter_le ..
        exact (load_sub je U y).trans (small Q q (by omega) y (mem_filter.mp v).1)
    have rem : (group Q b i).filter (· ∈ X) ⊂ group Q b i := by
      refine ⟨filter_subset ..,fun k => (mem_filter.mp a).2 _ r (fun y v => ?_)⟩
      exact (mem_filter.mp (show y ∈ X from (mem_filter.mp (k v)).2)).1
    have := card_lt_card rem
    have k := sum_le_sum two
    rw [sum_const,smul_eq_mul,sz] at k
    unfold w
    rw [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,sz]
    omega
  obtain ⟨f,p,good⟩ := fit.colour
  refine ⟨f,?_,?_⟩
  · intro Q q x i y j n e
    let W := group Q b (b x)
    have u : x ∈ W := mem_filter.mpr ⟨i,rfl⟩
    have v : y ∈ W := mem_filter.mpr ⟨j,e.symm⟩
    have eq := eq_of_subset_of_card_le (insert_subset u (singleton_subset_iff.mpr v))
      ((h.1.small Q (fp q) (b x)).trans (card_pair n).ge)
    have k : W ∈ B := mem_biUnion.mpr ⟨Q,q,mem_pairs.mpr
      ⟨⟨b x,rfl⟩,by rw [← eq,card_pair n]⟩⟩
    obtain ⟨z,a,w,r,d⟩ := p W k
    rw [← eq] at a r
    simp only [mem_insert,mem_singleton] at a r
    intro same
    apply d
    rcases a with rfl|rfl <;> rcases r with rfl|rfl <;> first | rfl | exact same | exact same.symm
  intro t a
  by_cases keep : ∀ W ∈ B, ¬W ⊆ (U t).s
  · exact good _ (mem_filter.mpr ⟨a,keep⟩)
  push Not at keep
  obtain ⟨W,r,k⟩ := keep
  obtain ⟨x,i,y,j,n⟩ := p W r
  obtain ⟨Q,_,q⟩ := mem_biUnion.mp r
  obtain ⟨_,rfl⟩ := (mem_pairs.mp q).1
  exact ⟨x,k i,y,k j,(mem_filter.mp i).2.trans (mem_filter.mp j).2.symm,n⟩

end ThreeEdges.Forest
