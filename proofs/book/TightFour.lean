import OddBudget

/-! # Tight fours can all be reset together -/
namespace ThreeEdges.Rotate
open Finset
open scoped Classical

variable {V I T J : Type} [DecidableEq I] [DecidableEq V]
    {H : Finset V} {b : V → I} {U : T → Finset V} {R : J → Finset V}
    [Fintype T] [Fintype J] {A : Finset J} {i : I} {c : V → Ink}

def TwoUses (H : Finset V) (b : V → I) (R : J → Finset V) :=
  ∀ i, 4 ≤ (slice b H i).card → ∀ x ∈ slice b H i,
    (univ.filter fun j => x ∈ R j).card ≤ 2

omit [DecidableEq V] in
theorem full_ink (p : Proper H b c) (big : 4 ≤ (slice b H i).card) :
    (slice b H i).card = 4 ∧ ∑ x ∈ slice b H i, c x = 0 := by
  let K := slice b H i
  have inj : Set.InjOn c ↑K := by
    intro x a y h e
    by_contra n
    exact p x (mem_filter.mp a).1 y (mem_filter.mp h).1
      ((mem_filter.mp a).2.trans (mem_filter.mp h).2.symm) n e
  have size := card_image_iff.mpr inj
  have eq : K.image c = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by rw [size]; exact le_trans (by decide : (univ : Finset Ink).card ≤ 4) big)
  have zero : (∑ x : Ink, x) = 0 := by decide
  have h := sum_image (f := fun x => x) inj
  rw [eq,zero] at h
  rw [eq] at size
  exact ⟨size.symm.trans (by decide),h.symm⟩

theorem reset_four (sub : ∀ t, U t ⊆ H)
    (pairs : ∀ t i, touches b U i t → (slice b (U t) i).card = 2)
    (inc : ∀ j, R j ⊆ H) (bad : Blocked H b U R A) (ok : GoodOff H b U R A i c)
    (cost : 2 * loadAt b U i + ∑ j, (slice b (R j) i).card ≤ 9)
    (use : TwoUses H b R) (pos : (hits b R A i).Nonempty)
    (tight : (hits b R A i).card = 2 * (singles b R A i).card) :
    loadAt b U i = 0 ∧ ∃ g, Proper H b g ∧ ∀ j ∈ A, ∑ x ∈ slice b (R j) i, g x = 0 := by
  classical
  let B := hits b R A i
  let E := singles b R A i
  let K := slice b H i
  let w (j) := (slice b (R j) i).card
  have cheap := (local_bound sub pairs inc bad ok cost).2.2.2
  have p := card_pos.mpr pos
  obtain ⟨nb,ne,big,_⟩ := cheap.resolve_left (by omega)
  obtain ⟨four,zero⟩ := full_ink ok.1.1 big
  have small : E ⊆ B := filter_subset ..
  have low : 3 * B.card ≤ (∑ j ∈ B, w j) + 2 * E.card :=
    odd_cost (fun j m => (mem_filter.mp m).2)
  have upper : ∑ j ∈ B, w j ≤ ∑ j, w j := sum_le_sum_of_subset (subset_univ _)
  change B.card = 4 at nb
  change E.card = 2 at ne
  change 2 * loadAt b U i + ∑ j, w j ≤ 9 at cost
  have free : loadAt b U i = 0 := by omega
  have only (j) (m : j ∈ A) (n : j ∉ B) : w j = 0 := by
    have k : w j + ∑ l ∈ B, w l ≤ ∑ l, w l := by
      rw [← sum_insert n]
      exact sum_le_sum_of_subset (subset_univ _)
    obtain ⟨a,e⟩ := Nat.not_odd_iff_even.mp (show ¬Odd (w j) from
      fun h => n (mem_filter.mpr ⟨m,h⟩))
    omega
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < E.card by omega)
  obtain ⟨x,hx⟩ := card_eq_one.mp (show w a = 1 from (mem_filter.mp ha).2)
  have xmem := mem_filter.mp (show x ∈ slice b (R a) i by rw [hx]; simp)
  have xk : x ∈ K := mem_filter.mpr ⟨inc _ xmem.1,xmem.2⟩
  have miss : ∃ d ∈ B \ E, x ∉ R d := by
    by_contra! all
    have s : insert a (B \ E) ⊆ univ.filter fun j => x ∈ R j := by
      intro j m
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rcases mem_insert.mp m with rfl|u
      · exact xmem.1
      exact all j u
    have l := (card_le_card s).trans (use i big x xk)
    rw [card_insert_of_notMem (by simp [ha]),card_sdiff_of_subset small] at l
    omega
  obtain ⟨d,hd,absent⟩ := miss
  have db := (mem_sdiff.mp hd).1
  have ad : a ≠ d := by rintro rfl; exact (mem_sdiff.mp hd).2 ha
  have whole : slice b (R d) i = K.erase x := by
    apply eq_of_subset_of_card_le
    · intro y my
      exact mem_erase.mpr ⟨by rintro rfl; exact absent (mem_filter.mp my).1,
        mem_filter.mpr ⟨inc _ (mem_filter.mp my).1,(mem_filter.mp my).2⟩⟩
    have n : w d ≠ 1 := fun e => (mem_sdiff.mp hd).2 (mem_filter.mpr ⟨db,e⟩)
    obtain ⟨z,hz⟩ := (show Odd (w d) from (mem_filter.mp db).2)
    change K.card = 4 at four
    rw [card_erase_of_mem xk,four]
    change 4 - 1 ≤ w d
    omega
  have same : ∑ v ∈ slice b (R a) i, c v = ∑ v ∈ slice b (R d) i, c v := by
    rw [hx,sum_singleton,whole]
    exact add_left_cancel ((twice (c x)).trans ((add_sum_erase K c xk).trans zero).symm)
  let g := move b i (c x) c
  refine ⟨free,g,?_,fun j m => ?_⟩
  · intro u h v k e n eq
    unfold g move at eq
    rw [e] at eq
    exact ok.1.1 _ h _ k e n (add_right_cancel eq)
  by_cases n : j ∈ B
  · have s := rigid sub pairs bad ok free nb only j a d n (small ha) db ad same
    rw [hx,sum_singleton] at s
    have id : slice b (slice b (R j) i) i = slice b (R j) i := by simp [slice,filter_filter]
    unfold g
    rw [move_sum,id,s,ite_eq_left (mem_filter.mp n).2,twice]
  have e : slice b (R j) i = ∅ := card_eq_zero.mp (only _ m n)
  rw [e,sum_empty]


/-- A request with exactly one nonempty even part, of size two. -/
def OnePair (b : V → I) (D : Finset V) :=
  ∃ i, (slice b D i).card = 2 ∧
    ∀ k, k ≠ i → (slice b D k).card = 0 ∨ Odd (slice b D k).card

omit [DecidableEq V] [Fintype J] in
theorem mass [Fintype I] (b : V → I) (R : J → Finset V) (A : Finset J) :
    (∑ i, (hits b R A i).card) = ∑ j ∈ A, oddCount b (R j) ∧
    (∑ i, (singles b R A i).card) = ∑ j ∈ A, singleCount b (R j) := by
  have eq (i) : singles b R A i = A.filter fun j => (slice b (R j) i).card = 1 := by
    ext j
    simp only [singles,hits,mem_filter]
    exact ⟨fun a => ⟨a.1.1,a.2⟩,fun a => ⟨⟨a.1,by rw [a.2]; decide⟩,a.2⟩⟩
  simp only [eq,hits]
  exact ⟨sum_hits A (fun j i => Odd (slice b (R j) i).card),
    sum_hits A (fun j i => (slice b (R j) i).card = 1)⟩

omit [DecidableEq V] in
theorem paste {g : I → V → Ink} (h : Fit H b U c)
    (ok : ∀ i, Proper H b (g i))
    (keep : ∀ i, loadAt b U i ≠ 0 → g i = c) :
    Fit H b U (fun x => g (b x) x) := by
  classical
  have eq (t) (x) (m : x ∈ U t) : g (b x) x = c x := by
    have mem : t ∈ univ.filter (touches b U (b x)) :=
      mem_filter.mpr ⟨mem_univ _,mem_image_of_mem _ m⟩
    rw [keep _ (card_pos.mpr ⟨t,mem⟩).ne']
  have same (t) : ∑ x ∈ U t, g (b x) x = ∑ x ∈ U t, c x := sum_congr rfl (eq t)
  refine ⟨?_,?_,fun t => ?_⟩
  · intro x a y k e n
    dsimp only
    rw [e]
    exact ok _ x a y k e n
  · simp only [same]
    exact h.2.1
  obtain ⟨v,p⟩ := h.2.2 t
  exact ⟨v,by rwa [filter_congr (s := U t) (q := fun x => c x = v)
    (fun x hx => by dsimp only; rw [eq t x hx])]⟩

variable [Fintype I]

theorem remains {D : Finset V} (inc : D ⊆ H) (ok : Proper H b c)
    (zero : ∀ i, Odd (slice b D i).card → ∑ x ∈ slice b D i, c x = 0)
    (pair : OnePair b D) : ∑ x ∈ D, c x ≠ 0 := by
  obtain ⟨i,h,p⟩ := pair
  rw [← sum_fiberwise D b c]
  change ∑ k, ∑ x ∈ slice b D k, c x ≠ 0
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · obtain ⟨x,y,n,e⟩ := card_eq_two.mp h
    have l := mem_filter.mp (show x ∈ slice b D i by rw [e]; simp)
    have r := mem_filter.mp (show y ∈ slice b D i by rw [e]; simp)
    rw [e,sum_pair n]
    exact fun v => ok x (inc l.1) y (inc r.1) (l.2.trans r.2.symm) n
      (add_right_cancel (v.trans (twice _).symm))
  intro k _ n
  rcases p k n with e|m
  · rw [card_eq_zero.mp e,sum_empty]
  exact zero _ m

theorem balanced (start : ∃ c, Fit H b U c)
    (sub : ∀ t, U t ⊆ H)
    (pairs : ∀ t i, touches b U i t → (slice b (U t) i).card = 2)
    (inc : ∀ j, R j ⊆ H)
    (cost : ∀ i, 2 * loadAt b U i + ∑ j, (slice b (R j) i).card ≤ 9)
    (use : TwoUses H b R)
    (D : Finset J) (rate : ∀ j ∈ D, 2 * singleCount b (R j) ≤ oddCount b (R j))
    (extra : ∀ j ∈ D, 2 * singleCount b (R j) = oddCount b (R j) → OnePair b (R j)) :
    ∃ c, Fit H b U c ∧ ∀ j ∈ D, ∑ x ∈ R j, c x ≠ 0 := by
  classical
  by_contra no
  have bad : Blocked H b U R D := no
  obtain ⟨A,ad,_,fail,off⟩ := least start bad
  have low (i : I) (_ : i ∈ univ) :
      (hits b R A i).card ≤ 2 * (singles b R A i).card := by
    rcases (hits b R A i).eq_empty_or_nonempty with e|m
    · simp [e]
    obtain ⟨c,h⟩ := off i m
    exact (local_bound sub pairs inc fail h (cost i)).2.1
  have k := sum_le_sum low
  rw [← mul_sum,(mass b R A).1,(mass b R A).2,mul_sum] at k
  have eq := le_antisymm k (sum_le_sum (s := A) (fun j m => rate j (ad m)))
  have jt (j) (m : j ∈ A) : 2 * singleCount b (R j) = oddCount b (R j) :=
    (sum_eq_sum_iff_of_le (fun j m => rate j (ad m))).mp eq.symm j m
  rw [← mul_sum,← (mass b R A).1,← (mass b R A).2,mul_sum] at eq
  have it := (sum_eq_sum_iff_of_le low).mp eq
  obtain ⟨c,h⟩ := start
  have piece (i) : ∃ g, Proper H b g ∧ (loadAt b U i ≠ 0 → g = c) ∧
      ∀ j ∈ A, Odd (slice b (R j) i).card → ∑ x ∈ slice b (R j) i, g x = 0 := by
    rcases (hits b R A i).eq_empty_or_nonempty with e|m
    · refine ⟨c,h.1,fun _ => rfl,fun j a n => ?_⟩
      have l : j ∈ hits b R A i := mem_filter.mpr ⟨a,n⟩
      simp [e] at l
    obtain ⟨d,u⟩ := off i m
    obtain ⟨free,g,p,t⟩ := reset_four sub pairs inc fail u (cost i) use m (it i (mem_univ _))
    exact ⟨g,p,fun n => (n free).elim,fun j a _ => t _ a⟩
  choose g hg using piece
  have fit := paste (g := g) h (fun i => (hg i).1) (fun i => (hg i).2.1)
  apply fail
  refine ⟨_,fit,fun j m => remains (inc j) fit.1 ?_ (extra j (ad m) (jt j m))⟩
  intro i n
  exact (sum_congr rfl (g := g i) (fun x l => by rw [(mem_filter.mp l).2])).trans
    ((hg i).2.2 _ m n)

end ThreeEdges.Rotate
