import Patterns

/-! # Rotate first, translate second

Colour within each part injectively with two bits. Each request
uses two vertices in each part it touches. We want some colour
to occur an odd number of times in each request.
-/
namespace ThreeEdges.Rotate
open Finset
open scoped Classical

abbrev Ink := ZMod 2 × ZMod 2

theorem twice : ∀ x : Ink, x + x = 0 := by decide

def spin (i : Fin 3) (x : Ink) : Ink :=
  if i = 0 then x else if i = 1 then (x.2,x.1+x.2) else (x.1+x.2,x.1)

theorem spin_diff : ∀ (i : Fin 3) (x y : Ink), x ≠ y → spin i x ≠ spin i y := by decide

theorem separate : ∀ (i j : Fin 3) (x y : Ink), x ≠ y →
    spin i x + spin i y = spin j x + spin j y → i = j := by decide

variable {V I T : Type} [DecidableEq I] [DecidableEq V] {H : Finset V}
    {b : V → I} {U : T → Finset V}

def Proper (H : Finset V) (b : V → I) (c : V → Ink) :=
  ∀ x ∈ H, ∀ y ∈ H, b x = b y → x ≠ y → c x ≠ c y

def OddAt (A : Finset V) (c : V → Ink) :=
  ∃ a, ¬ Even (A.filter fun x => c x = a).card

def slice (b : V → I) (A : Finset V) (i : I) := A.filter fun x => b x = i
def touches (b : V → I) (U : T → Finset V) (i : I) (t : T) := i ∈ (U t).image b
def turn (b : V → I) (i : I) (j : Fin 3) (c : V → Ink) (x : V) :=
  if b x = i then spin j (c x) else c x

omit [DecidableEq V] in
theorem rotate {c : V → Ink} (h : Proper H b c) (i : I) (j : Fin 3) :
    Proper H b (turn b i j c) := by
  intro x a y k eq ne
  simp only [turn,eq]
  split
  · exact spin_diff _ _ _ (h x a y k eq ne)
  exact h x a y k eq ne


/-- The other parts fix the difference that would make the sum vanish. -/
theorem unique_turn {A : Finset V} (sub : A ⊆ H) {i : I} (pair : (slice b A i).card = 2)
    {c : V → Ink} (h : Proper H b c) {j k : Fin 3}
    (a : ∑ x ∈ A, turn b i j c x = 0)
    (d : ∑ x ∈ A, turn b i k c x = 0) : j = k := by
  obtain ⟨x,y,n,e⟩ := card_eq_two.mp pair
  have l := mem_filter.mp (show x ∈ slice b A i by rw [e]; simp)
  have r := mem_filter.mp (show y ∈ slice b A i by rw [e]; simp)
  have split (m) : ∑ z ∈ A, turn b i m c z =
      spin m (c x) + spin m (c y) + ∑ z ∈ A with b z ≠ i, c z := by
    rw [← sum_filter_add_sum_filter_not A (fun z => b z = i)]
    unfold slice at e
    rw [e,sum_pair n]
    simp only [turn,l.2,r.2,↓reduceIte]
    exact congrArg (_ + ·) (sum_congr rfl fun z t => ite_eq_right (mem_filter.mp t).2)
  apply separate j k _ _ (h x (sub l.1) y (sub r.1) (l.2.trans r.2.symm) n)
  exact add_right_cancel ((split j).symm.trans (a.trans (d.symm.trans (split k))))

variable [Fintype V] [Fintype T]

theorem thin_cost (start : ∃ c, Proper H b c) (sub : ∀ t, U t ⊆ H)
    (pairs : ∀ t i, touches b U i t → (slice b (U t) i).card = 2)
    : ∃ c, Proper H b c ∧ ∀ i, 3 * ((univ.filter (touches b U i)).filter
      fun t => ∑ x ∈ U t, c x = 0).card ≤ (univ.filter (touches b U i)).card := by
  classical
  let score := fun (c : V → Ink) (t : T) => if ∑ x ∈ U t, c x = 0 then 1 else 0
  obtain ⟨g,good⟩ := start
  obtain ⟨c,h,best⟩ := exists_min_image (univ.filter (Proper H b)) (fun c => ∑ t, score c t)
    ⟨g,mem_filter.mpr ⟨mem_univ _,good⟩⟩
  have ok := (mem_filter.mp h).2
  refine ⟨c,ok,fun i => ?_⟩
  let A := univ.filter (touches b U i)
  let d := fun j => turn b i j c
  have loc (j) : ∑ t ∈ A, score c t ≤ ∑ t ∈ A, score (d j) t := by
    have k := best (d j) (mem_filter.mpr ⟨mem_univ _,rotate ok i j⟩)
    have eq : ∑ t with ¬touches b U i t, score (d j) t =
        ∑ t with ¬touches b U i t, score c t := by
      apply sum_congr rfl
      intro t m
      have e : ∑ x ∈ U t, d j x = ∑ x ∈ U t, c x := by
        apply sum_congr rfl
        intro x u
        exact ite_eq_right fun r => (mem_filter.mp m).2 (mem_image.mpr ⟨x,u,r⟩)
      simp only [score,e]
    rw [← sum_filter_add_sum_filter_not univ (touches b U i) (score c),
      ← sum_filter_add_sum_filter_not univ (touches b U i) (score (d j)),eq] at k
    exact Nat.le_of_add_le_add_right k
  have count (t) (m : t ∈ A) : ∑ j, score (d j) t ≤ 1 := by
    have small : (univ.filter fun j => ∑ x ∈ U t, d j x = 0).card ≤ 1 := by
      apply card_le_one.mpr
      intro j a k l
      exact unique_turn (sub t) (pairs t i (mem_filter.mp m).2) ok (mem_filter.mp a).2 (mem_filter.mp l).2
    rwa [card_filter] at small
  have r := sum_le_sum (s := univ) (fun j _ => loc j)
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,sum_comm] at r
  have l := r.trans (sum_le_sum count)
  rw [sum_const,smul_eq_mul,mul_one] at l
  rw [card_filter]
  exact l


omit [Fintype V] [DecidableEq V] in
theorem odd_of_sum {A : Finset V} {c : V → Ink} (nz : ∑ x ∈ A, c x ≠ 0) :
    OddAt A c := by
  classical
  by_contra no
  unfold OddAt at no
  push Not at no
  apply nz
  rw [← sum_fiberwise A c c]
  apply sum_eq_zero
  intro i _
  have e : ∑ x ∈ A with c x = i, c x = ∑ _x ∈ A with c _x = i, i :=
    sum_congr rfl fun x a => (mem_filter.mp a).2
  obtain ⟨m,h⟩ := no i
  rw [e,sum_const,h,add_smul,← smul_add,twice,smul_zero]

omit [Fintype V] [DecidableEq V] in
theorem shift_sum {A : Finset V}
    (pairs : ∀ i ∈ A.image b, (slice b A i).card = 2)
    (c : V → Ink) (s : I → Ink) :
    (∑ x ∈ A, (c x + s (b x))) = ∑ x ∈ A, c x := by
  rw [sum_add_distrib]
  suffices e : (∑ x ∈ A, s (b x)) = 0 by rw [e,add_zero]
  rw [← sum_fiberwise_of_maps_to (s := A) (g := b) (t := A.image b)
    (fun _ h => mem_image_of_mem _ h)]
  apply sum_eq_zero
  intro i a
  have p := pairs i a
  unfold slice at p
  rw [sum_congr rfl (g := fun _ => s i) (fun x h => congrArg s (mem_filter.mp h).2),
    sum_const,p,two_smul,twice]

/-- At most five requests may use any one part. All requests get an odd
multiplicity, irrespective of how many parts a single request uses. -/
theorem efficient (start : ∃ c, Proper H b c) (sub : ∀ t, U t ⊆ H)
    (pos : ∀ t, (U t).Nonempty)
    (pairs : ∀ t i, touches b U i t → (slice b (U t) i).card = 2)
    (load : ∀ i, (univ.filter (touches b U i)).card ≤ 5) :
    ∃ c, Proper H b c ∧ (∀ i, 3 * ((univ.filter (touches b U i)).filter
      fun t => ∑ x ∈ U t, c x = 0).card ≤ (univ.filter (touches b U i)).card) ∧ ∀ t, OddAt (U t) c := by
  classical
  obtain ⟨c,ok,cost⟩ := thin_cost start sub pairs
  choose v hv using pos
  let active (i : I) := (univ.filter (touches b U i)).filter fun t => ∑ x ∈ U t, c x = 0
  have thin (i) : (active i).card ≤ 1 := by
    have h : 3 * (active i).card ≤ 5 := (cost i).trans (load i)
    omega
  have localChoice (i) : ∃ a : Ink, ∀ t ∈ active i, ∀ x ∈ U t, b x = i →
      (c x + a = 0 ↔ x = v t) := by
    rcases (active i).eq_empty_or_nonempty with e|⟨t,m⟩
    · exact ⟨0,by simp [e]⟩
    suffices k : ∃ a : Ink, ∀ x ∈ U t, b x = i → (c x + a = 0 ↔ x = v t) by
      obtain ⟨a,h⟩ := k
      exact ⟨a,fun u l => (card_le_one.mp (thin i) _ l _ m).symm ▸ h⟩
    by_cases h : b (v t) = i
    · refine ⟨c (v t),fun x a e => ⟨fun l => ?_,by rintro rfl;exact twice _⟩⟩
      exact Classical.byContradiction fun ne =>
        ok _ (sub t a) _ (sub t (hv t)) (e.trans h.symm) ne
          (add_right_cancel (l.trans (twice _).symm))
    have p := pairs t i (mem_filter.mp (mem_filter.mp m).1).2
    have small := (card_image_le (f := c) (s := slice b (U t) i)).trans p.le
    obtain ⟨a,n⟩ := exists_mem_notMem_of_card_lt_card
      (show ((slice b (U t) i).image c).card < (univ : Finset Ink).card from
        lt_of_le_of_lt small (by decide))
    refine ⟨a,fun x l e => ⟨fun k => ?_,fun r => (h (r ▸ e)).elim⟩⟩
    exact (n.2 (mem_image.mpr ⟨x,mem_filter.mpr ⟨l,e⟩,add_right_cancel (k.trans (twice a).symm)⟩)).elim
  choose s hs using localChoice
  let f := fun x => c x + s (b x)
  refine ⟨f,?_,?_,?_⟩
  · intro x a y k e n eq
    unfold f at eq
    rw [e] at eq
    exact ok _ a _ k e n (add_right_cancel eq)
  · intro i
    simp only [f,shift_sum (pairs _) c s]
    exact cost i
  intro t
  by_cases z : ∑ x ∈ U t, c x = 0
  · have hit (x) (a : x ∈ U t) : f x = 0 ↔ x = v t :=
      hs _ t (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,mem_image_of_mem _ a⟩,z⟩) x a rfl
    have e : ((U t).filter fun x => f x = 0) = {v t} := by
      apply eq_singleton_iff_unique_mem.mpr
      exact ⟨mem_filter.mpr ⟨hv t,(hit _ (hv t)).mpr rfl⟩,fun x a =>
        (hit _ (mem_filter.mp a).1).mp (mem_filter.mp a).2⟩
    exact ⟨0,by rw [e,card_singleton];simp⟩
  exact odd_of_sum (fun e => z ((shift_sum (pairs t) c s).symm.trans e))

theorem thin (start : ∃ c, Proper H b c) (sub : ∀ t, U t ⊆ H)
    (pairs : ∀ t i, touches b U i t → (slice b (U t) i).card = 2)
    (load : ∀ i, (univ.filter (touches b U i)).card ≤ 5) :
    ∃ c, Proper H b c ∧ ∀ i, ((univ.filter (touches b U i)).filter
      fun t => ∑ x ∈ U t, c x = 0).card ≤ 1 := by
  obtain ⟨c,h,k⟩ := thin_cost start sub pairs
  exact ⟨c,h,fun i => by have := (k i).trans (load i); omega⟩

theorem odd_colouring (start : ∃ c, Proper H b c) (sub : ∀ t, U t ⊆ H)
    (pos : ∀ t, (U t).Nonempty)
    (pairs : ∀ t i, touches b U i t → (slice b (U t) i).card = 2)
    (load : ∀ i, (univ.filter (touches b U i)).card ≤ 5) :
    ∃ c, Proper H b c ∧ (∀ i, ((univ.filter (touches b U i)).filter
      fun t => ∑ x ∈ U t, c x = 0).card ≤ 1) ∧ ∀ t, OddAt (U t) c := by
  obtain ⟨c,h,k,o⟩ := efficient start sub pos pairs load
  exact ⟨c,h,fun i => by have := (k i).trans (load i); omega,o⟩

end ThreeEdges.Rotate
