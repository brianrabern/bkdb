import SpareBit

/-! # What can still move after the paired requests have been met? -/
namespace ThreeEdges.Rotate
open Finset
open scoped Classical
variable {V I T J : Type} [DecidableEq I] [DecidableEq V]
    {H : Finset V} {b : V → I} {U : T → Finset V} {R : J → Finset V}
    [Fintype T]

noncomputable def loadAt (b : V → I) (U : T → Finset V) (i : I) :=
  (univ.filter (touches b U i)).card

def Fit (H : Finset V) (b : V → I) (U : T → Finset V) (c : V → Ink) :=
  Proper H b c ∧ (∀ i, 3 * ((univ.filter (touches b U i)).filter
    fun t => ∑ x ∈ U t, c x = 0).card ≤ loadAt b U i) ∧ ∀ t, OddAt (U t) c

def move (b : V → I) (i : I) (z : Ink) (c : V → Ink) (x : V) :=
  c x + if b x = i then z else 0

omit [DecidableEq V] in
theorem move_sum (A : Finset V) (i : I) (z : Ink) (c : V → Ink) :
    (∑ x ∈ A, move b i z c x) =
    (∑ x ∈ A, c x) + if Odd (slice b A i).card then z else 0 := by
  unfold move slice
  rw [sum_add_distrib,← sum_filter,sum_const]
  split
  next h =>
    obtain ⟨m,e⟩ := h
    rw [e,add_smul,mul_comm,mul_smul,two_smul,twice,smul_zero,one_smul,zero_add]
  next h =>
    obtain ⟨m,e⟩ := Nat.not_odd_iff_even.mp h
    rw [e,add_smul,← smul_add,twice,smul_zero]

theorem room {c : V → Ink} (fit : Fit H b U c) (sub : ∀ t, U t ⊆ H)
    (pairs : ∀ t i, touches b U i t → (slice b (U t) i).card = 2)
    (i : I) (cap : loadAt b U i ≤ 5) :
    ∃ z : Ink, z ≠ 0 ∧ ∀ a, loadAt b U i ≤ 2 ∨ a = 0 ∨ a = z →
      Fit H b U (move b i a c) := by
  classical
  let A := (univ.filter (touches b U i)).filter fun t => ∑ x ∈ U t, c x = 0
  have bound : 3 * A.card ≤ loadAt b U i := fit.2.1 i
  have bit : ∃ z : Ink, z ≠ 0 ∧ ∀ a, loadAt b U i ≤ 2 ∨ a = 0 ∨ a = z →
      ∀ t ∈ A, ∀ u : Ink, ((slice b (U t) i).filter fun x => move b i a c x = u).card =
        ((slice b (U t) i).filter fun x => c x = u).card := by
    rcases A.eq_empty_or_nonempty with e|⟨t,m⟩
    · exact ⟨(1,0),by decide,by simp [e]⟩
    have pos := card_pos.mpr (show A.Nonempty from ⟨t,m⟩)
    obtain ⟨z,n,k⟩ := pair_swap fit.1 (sub t) (pairs t i (mem_filter.mp (mem_filter.mp m).1).2)
    refine ⟨z,n,fun a ha j hj => ?_⟩
    have eq : j = t := card_le_one.mp (show A.card ≤ 1 by omega) _ hj _ m
    subst j
    exact k (fun l => if l = i then a else 0) (by simpa using ha.resolve_left (by omega))
  obtain ⟨z,n,k⟩ := bit
  refine ⟨z,n,fun a ha => ?_⟩
  let s : I → Ink := fun l => if l = i then a else 0
  have fix (t) : ∑ x ∈ U t, move b i a c x = ∑ x ∈ U t, c x := shift_sum (pairs t) c s
  refine ⟨?_,?_,?_⟩
  · intro x p y q e ne h
    unfold move at h
    rw [e] at h
    exact fit.1 _ p _ q e ne (add_right_cancel h)
  · simp only [fix]
    exact fit.2.1
  intro t
  by_cases zero : ∑ x ∈ U t, c x = 0
  · apply keep_odd (b := b) (s := s) (fit.2.2 t)
    intro l hl u
    by_cases e : l = i
    · subst l
      exact k a ha t (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hl⟩,zero⟩) u
    congr 1
    exact filter_congr fun x hx => by simp [s,(mem_filter.mp hx).2,e]
  exact odd_of_sum (by rwa [fix])

omit [DecidableEq V] in
theorem free_turn {c : V → Ink} (fit : Fit H b U c) {i : I} (free : loadAt b U i = 0)
    (r : Fin 3) : Fit H b U (turn b i r c) := by
  classical
  have eq (t) (x) (h : x ∈ U t) : turn b i r c x = c x := by
    have ne : b x ≠ i := fun e => by
      have m : t ∈ univ.filter (touches b U i) :=
        mem_filter.mpr ⟨mem_univ _,mem_image.mpr ⟨x,h,e⟩⟩
      exact (card_pos.mpr ⟨t,m⟩).ne' free
    simp [turn,ne]
  have same (t) : ∑ x ∈ U t, turn b i r c x = ∑ x ∈ U t, c x := sum_congr rfl (eq t)
  refine ⟨rotate fit.1 i r,?_,fun t => ?_⟩
  · simp only [same]
    exact fit.2.1
  obtain ⟨a,h⟩ := fit.2.2 t
  exact ⟨a,by rwa [filter_congr (s := U t) (q := fun x => c x = a)
    (fun x hx => by rw [eq t x hx])]⟩


noncomputable def hits (b : V → I) (R : J → Finset V) (A : Finset J) (i : I) :=
  A.filter fun j => Odd (slice b (R j) i).card

def GoodOff (H : Finset V) (b : V → I) (U : T → Finset V) (R : J → Finset V)
    (A : Finset J) (i : I) (c : V → Ink) :=
  Fit H b U c ∧ ∀ j ∈ A, j ∉ hits b R A i → ∑ x ∈ R j, c x ≠ 0

def Blocked (H : Finset V) (b : V → I) (U : T → Finset V) (R : J → Finset V)
    (A : Finset J) :=
  ¬∃ c, Fit H b U c ∧ ∀ j ∈ A, ∑ x ∈ R j, c x ≠ 0

omit [DecidableEq V] in
theorem least [DecidableEq J] {D : Finset J} (start : ∃ c, Fit H b U c) (bad : Blocked H b U R D) :
    ∃ A : Finset J, A ⊆ D ∧ A.Nonempty ∧ Blocked H b U R A ∧
      ∀ i, (hits b R A i).Nonempty → ∃ c, GoodOff H b U R A i c := by
  classical
  let F := D.powerset.filter (Blocked H b U R)
  obtain ⟨A,m,k⟩ := exists_min_image F card ⟨D,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,bad⟩⟩
  have sub := mem_powerset.mp (mem_filter.mp m).1
  have a := (mem_filter.mp m).2
  refine ⟨A,sub,?_,a,?_⟩
  · by_contra! empty
    obtain ⟨c,h⟩ := start
    exact a ⟨c,h,by simp [empty]⟩
  rintro i ⟨j,hj⟩
  have mem := (mem_filter.mp hj).1
  have ok : ¬Blocked H b U R (A.erase j) := fun e =>
    (card_erase_lt_of_mem mem).not_ge (k _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset ..).trans sub),e⟩))
  obtain ⟨c,h,w⟩ := not_not.mp ok
  exact ⟨c,h,fun l v u => w _ (mem_erase.mpr ⟨by rintro rfl; contradiction,v⟩)⟩

omit [DecidableEq V] in
theorem forbidden {A : Finset J} {i : I} {c : V → Ink} (bad : Blocked H b U R A)
    (ok : GoodOff H b U R A i c) {z : Ink} (allow : Fit H b U (move b i z c)) :
    z ∈ (hits b R A i).image (fun j => ∑ x ∈ R j, c x) := by
  classical
  by_contra miss
  apply bad
  refine ⟨_,allow,fun j m e => ?_⟩
  rw [move_sum] at e
  split at e
  next h =>
    exact miss (mem_image.mpr ⟨j,mem_filter.mpr ⟨m,h⟩,add_right_cancel (e.trans (twice _).symm)⟩)
  next h =>
    rw [add_zero] at e
    exact ok.2 j m (fun n => h (mem_filter.mp n).2) e

theorem pressure {A : Finset J} {i : I} {c : V → Ink}
    (sub : ∀ t, U t ⊆ H)
    (pairs : ∀ t i, touches b U i t → (slice b (U t) i).card = 2)
    (bad : Blocked H b U R A) (ok : GoodOff H b U R A i c)
    (cap : loadAt b U i ≤ 5) :
    2 ≤ (hits b R A i).card ∧
    (loadAt b U i ≤ 2 → 4 ≤ (hits b R A i).card) ∧
    (loadAt b U i ≤ 2 → (hits b R A i).card = 4 →
      Set.InjOn (fun j => ∑ x ∈ R j, c x) ↑(hits b R A i)) := by
  classical
  obtain ⟨z,n,k⟩ := room ok.1 sub pairs i cap
  let B := (hits b R A i).image (fun j => ∑ x ∈ R j, c x)
  have two : ({z,0} : Finset Ink) ⊆ B := by
    intro x h
    exact forbidden bad ok (k x (Or.inr (by simpa [or_comm] using h)))
  have bound : 2 ≤ (hits b R A i).card := by
    simpa [n] using (card_le_card two).trans card_image_le
  have full (l : loadAt b U i ≤ 2) : B.card = 4 := by
    have e : B = univ := eq_univ_of_forall fun x => forbidden bad ok (k x (Or.inl l))
    rw [e]
    decide
  refine ⟨bound,fun l => (full l) ▸ ?_,fun l h => card_image_iff.mp ((full l).trans h.symm)⟩
  exact card_image_le

end ThreeEdges.Rotate
