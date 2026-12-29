import ChaseFive

/-! # Extending prescribed colours at the ends of arrows

Give each vertex two outgoing places. Outside a precoloured region,
a vertex with at most one incoming arrow can be coloured last.
If no such vertex exists, every arrow stays outside the region.
-/
namespace ThreeEdges.Slots
open Finset SimpleGraph BK9 BK9.V3
open scoped Classical
variable {V : Type} [DecidableEq V] {H A D W : Finset V}
  {f : Head V} {s t : V × Bool}

def Shut (f : Head V) (A : Finset V) := ∀ e, e.1 ∈ A → f e ∈ A

theorem shuts (many : ∀ x ∈ D, 2 ≤ ((places D).filter fun e => f e = x).card) :
    Shut f D := by
  have bound := sum_le_sum many
  simp only [card_filter,sum_const,smul_eq_mul] at bound
  rw [sum_comm] at bound
  have eq (u : V × Bool) : (∑ x ∈ D, if f u = x then 1 else 0) =
      if f u ∈ D then (1 : ℕ) else 0 := by rw [sum_ite_eq]
  simp_rw [eq] at bound
  rw [← card_filter,mul_comm,← slots] at bound
  have all := eq_of_subset_of_card_le (filter_subset (fun e => f e ∈ D) (places D)) bound
  exact fun e m => (mem_filter.mp (all.ge (used.mpr m))).2

/-- An arbitrary colouring on A can be kept. The inequalities required
here are those with tails in D and heads in A or D. -/
theorem outside [Fintype V] (sep : Disjoint A D)
    (none : ∀ W ⊆ D, ¬ Five f W) (c : V → ℕ) :
    ∃ d : V → ℕ, (∀ x ∈ A, d x = c x) ∧ (∀ x ∈ D, d x < 4) ∧
      ∀ e, e.1 ∈ D → f e ∈ A ∪ D → e.1 ≠ f e → d e.1 ≠ d (f e) := by
  classical
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    by_cases all : ∀ x ∈ D, 2 ≤ ((places D).filter fun e => f e = x).card
    · obtain ⟨b,k,p⟩ := brooks none
      have out := shuts all
      refine ⟨fun x => if x ∈ D then b x else c x,
        fun x h => ite_eq_right (disjoint_left.mp sep h),fun x h => by simp [h,k x h],?_⟩
      intro e m _ n
      simp only [ite_eq_left m,ite_eq_left (out e m)]
      exact p _ m _ (out e m) ⟨n,.inl ⟨e.2,rfl⟩⟩
    push Not at all
    obtain ⟨x,h,small⟩ := all
    obtain ⟨b,old,bnd,ok⟩ := ih (D.erase x) (erase_ssubset h)
      (sep.mono_right (erase_subset ..)) (fun W sub => none W (sub.trans (erase_subset ..)))
    let I := (places D).filter fun e => f e = x
    let F := (univ.image fun i => b (f (x,i))) ∪ I.image (fun e => b e.1)
    have size : F.card < (range 4).card := by
      have v : F.card ≤ 2 + I.card := (card_union_le ..).trans
        (Nat.add_le_add (card_image_le.trans (by simp)) card_image_le)
      change I.card < 2 at small
      rw [card_range]; omega
    obtain ⟨z,k,n⟩ := exists_mem_notMem_of_card_lt_card size
    refine ⟨fun y => if y = x then z else b y,fun y a => ?_,fun y a => ?_,?_⟩
    · dsimp only
      rw [ite_eq_right (show y ≠ x from fun e => disjoint_left.mp sep a (e.symm ▸ h)),old y a]
    · dsimp only
      split
      · exact mem_range.mp k
      next ne => exact bnd y (mem_erase.mpr ⟨ne,a⟩)
    intro e m q ne
    dsimp only
    by_cases u : e.1 = x
    · rw [ite_eq_left u,ite_eq_right (show f e ≠ x from fun l => ne (u.trans l.symm))]
      intro eq
      apply n
      rw [eq]
      exact mem_union_left _ (mem_image.mpr ⟨e.2,mem_univ _,by rw [← u]⟩)
    rw [ite_eq_right u]
    split
    next eq =>
      intro l
      apply n
      rw [← l]
      exact mem_union_right _ (mem_image.mpr ⟨e,mem_filter.mpr ⟨used.mpr m,eq⟩,rfl⟩)
    next v =>
      exact ok e (mem_erase.mpr ⟨u,m⟩)
        (mem_union.mpr ((mem_union.mp q).imp_right fun i => mem_erase.mpr ⟨v,i⟩)) ne


/-- Delete a specified arrow from a five and put zero on both ends. -/
theorem Five.openAt (h : Five f W) (a : s.1 ∈ W) :
    ∃ c : V → ℕ, (∀ x ∈ W, c x < 4) ∧ c s.1 = 0 ∧ c (f s) = 0 ∧
      ∀ e, e.1 ∈ W → e ≠ s → c e.1 ≠ c (f e) := by
  let U := W.erase s.1
  have num : Fintype.card ↥U = 4 := by
    rw [Fintype.card_coe,show U = W.erase s.1 from rfl,card_erase_of_mem a,h.1]
  have b : f s ∈ U := mem_erase.mpr ⟨(h.inside a).2.symm,(h.inside a).1⟩
  let l := Fintype.equivFinOfCardEq num
  let k := l.trans (Equiv.swap (l ⟨f s,b⟩) 0)
  let c := fun x => if m : x ∈ U then (k ⟨x,m⟩).val else 0
  have bound (x) : c x < 4 := by unfold c;split; exact Fin.isLt _; decide
  have z : c s.1 = 0 := by simp [c,U]
  have y : c (f s) = 0 := by simp [c,b,k]
  have unique (x) (m : x ∈ U) (w) (n : w ∈ U) (e : c x = c w) : x = w := by
    rw [show c x = _ from dite_eq_left m,show c w = _ from dite_eq_left n] at e
    exact congrArg Subtype.val (k.injective (Fin.ext e))
  refine ⟨c,fun x _ => bound x,z,y,?_⟩
  intro e m ne eq
  obtain ⟨i,j⟩ := h.inside (e := e) m
  apply ne
  apply h.full.2 (used.mpr m) (used.mpr a)
  by_cases q : e.1 = s.1
  · have v := unique _ (mem_erase.mpr ⟨show f e ≠ s.1 from fun t => j (q.trans t.symm),i⟩)
      _ b (eq.symm.trans (by rw [q,z,y]))
    simp [link,q,v]
  have u : e.1 ∈ U := mem_erase.mpr ⟨q,m⟩
  by_cases r : f e = s.1
  · have v := unique _ u _ b (eq.trans (by rw [r,z,y]))
    simp [link,r,v,pair_comm]
  exact (j (unique _ u _ (mem_erase.mpr ⟨r,i⟩) eq)).elim

end ThreeEdges.Slots
