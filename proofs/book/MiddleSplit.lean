import FirstSplit

/-! # A vertex with room cannot meet only even splits -/
namespace ThreeEdges.Forest
open Finset
open scoped Classical
variable {V T : Type} [DecidableEq V] {A : Finset T} {P : Finset (Finset V)}
  {U : T → Bag V} {b : V → Bool} {Q : Finset V} {x : V}

def EvenSplit (u : Bag V) (b : V → Bool) := ∀ i, u.mass (group u.s b i) = 3

noncomputable def even (U : T → Bag V) (A : Finset T) (b : V → Bool) :=
  A.filter fun t => EvenSplit (U t) b

def turn (b : V → Bool) (x : V) := Function.update b x (!b x)

theorem untouched (n : x ∉ Q) (i) :
    group Q (turn b x) i = group Q b i := by
  apply filter_congr
  intro y h
  have k : y ≠ x := by rintro rfl;contradiction
  rw [turn,Function.update_of_ne k]

theorem move :
    group Q (turn b x) (b x) = (group Q b (b x)).erase x := by
  ext y
  rw [group,mem_filter]
  by_cases e : y = x
  · subst y;simp [turn]
  simp [turn,group,e]

theorem increase (h : x ∈ Q) :
    group Q (turn b x) (!b x) = insert x (group Q b (!b x)) := by
  ext y
  rw [group,mem_filter]
  by_cases e : y = x
  · subst y;simp [turn,h]
  simp [turn,group,e]

omit [DecidableEq V] in
theorem counts (Q : Finset V) (b : V → Bool) (i : Bool) :
    (group Q b i).card + (group Q b (!i)).card = Q.card := by
  have eq : group Q b (!i) = Q.filter (fun y => ¬b y = i) := by
    ext y
    cases i <;> simp [group]
  rw [eq]
  exact card_filter_add_card_filter_not ..

omit [DecidableEq V] in
theorem Bag.counts (u : Bag V) (C : Finset V) (b : V → Bool) (i : Bool) :
    u.mass (group C b i) + u.mass (group C b (!i)) = u.mass C := by
  have eq : group C b (!i) = C.filter (fun y => ¬b y = i) := by
    ext y
    cases i <;> simp [group]
  rw [eq]
  exact sum_filter_add_sum_filter_not ..

omit [DecidableEq V] in
theorem Bag.positive (u : Bag V) {C : Finset V} (h : x ∈ C) (a : x ∈ u.s) :
    0 < u.mass C := ((u.pos x).mp a).trans_le (single_le_sum (f := u.w) (fun _ _ => Nat.zero_le _) h)

theorem turn_success {u : Bag V} (h : x ∈ u.s) (k : EvenSplit u b) :
    Split u.s (turn b x) ∧ ¬EvenSplit u (turn b x) := by
  have l := u.small x
  have r := (u.pos x).mp h
  have e : u.mass (group u.s (turn b x) (b x)) + u.w x = 3 := by
    rw [move,← k (b x)]
    exact sum_erase_add _ _ (mem_filter.mpr ⟨h,rfl⟩)
  obtain ⟨y,m⟩ : (group u.s (turn b x) (b x)).Nonempty := by
    by_contra! empty
    rw [empty] at e
    simp [Bag.mass] at e
    omega
  refine ⟨⟨x,h,y,(mem_filter.mp m).1,?_⟩,fun z => by have := z (b x);omega⟩
  rw [(mem_filter.mp m).2]
  simp [turn]

def Best (U : T → Bag V) (A : Finset T) (P : Finset (Finset V)) (b : V → Bool) :=
  Start U A P b ∧ ∀ d, Start U A P d → (even U A b).card ≤ (even U A d).card

theorem Best.less (h : Best U A P b)
    (room : ∀ Q ∈ P, x ∈ Q → (group Q b (!b x)).card ≤ 1)
    (pos : 0 < load U A x) :
    load U (even U A b) x < load U A x := by
  classical
  by_contra! high
  have sub : even U A b ⊆ A := filter_subset ..
  have zero := sum_sdiff sub (f := fun t => (U t).w x)
  change _ + load U (even U A b) x = load U A x at zero
  have all (t) (a : t ∈ A) (v : x ∈ (U t).s) : EvenSplit (U t) b := by
    by_contra n
    have i : t ∈ A \ even U A b := mem_sdiff.mpr ⟨a,fun m => n (mem_filter.mp m).2⟩
    have l := single_le_sum (f := fun t => (U t).w x) (fun _ _ => Nat.zero_le _) i
    have := ((U t).pos x).mp v
    omega
  have good : Start U A P (turn b x) := by
    constructor
    · intro Q q i
      by_cases m : x ∈ Q
      · by_cases e : i = b x
        · rw [e,move]
          exact (card_erase_le ..).trans (h.1.small _ q _)
        have eq : i = !b x := by cases i <;> cases u : b x <;> simp_all only [Bool.not_true,
          Bool.not_false,not_true_eq_false]
        rw [eq,increase m]
        exact (card_insert_le ..).trans (Nat.succ_le_succ (room Q q m))
      rw [untouched m]
      exact h.1.small Q q i
    intro t a
    by_cases u : x ∈ (U t).s
    · exact (turn_success u (all _ a u)).1
    obtain ⟨y,l,z,r,n⟩ := h.1.split _ a
    exact ⟨y,l,z,r,by rw [turn,Function.update_of_ne (show y ≠ x by rintro rfl;contradiction),
      Function.update_of_ne (show z ≠ x by rintro rfl;contradiction)];exact n⟩
  have sub : even U A (turn b x) ⊆ even U A b := by
    intro t a
    obtain ⟨v,e⟩ := mem_filter.mp a
    by_cases m : x ∈ (U t).s
    · exact ((turn_success m (all _ v m)).2 e).elim
    exact mem_filter.mpr ⟨v,fun i => by rw [← untouched (b := b) m i];exact e i⟩
  obtain ⟨t,a,u⟩ := load_pos pos
  have k := all _ a u
  have eq := eq_of_subset_of_card_le sub (h.2 _ good)
  exact (turn_success u k).2 (mem_filter.mp (eq.ge (mem_filter.mpr ⟨a,k⟩))).2

theorem Best.cap (h : Best U A P b) (g : Data U A P) (x : V) :
    load U (even U A b) x ≤ 4 := by
  have le := load_sub (show even U A b ⊆ A from filter_subset ..) U x
  have k := g.cap x
  by_contra! high
  have t := h.less (x := x) (by
    intro Q q m
    by_cases s : 2 ≤ Q.card
    · by_cases l : 3 ≤ Q.card
      · have := g.three Q q l x m;omega
      have := g.edge Q q (by omega) x m;omega
    exact (card_filter_le ..).trans (by omega)) (by omega)
  omega

theorem Best.pair (h : Best U A P b) (g : Data U A P)
    (q : Q ∈ P) (more : 3 ≤ Q.card) (i) (big : (group Q b i).card = 2) (u : x ∈ group Q b i) :
    load U (even U A b) x ≤ 2 := by
  have le := load_sub (show even U A b ⊆ A from filter_subset ..) U x
  obtain ⟨a,k⟩ := mem_filter.mp u
  have l := g.three Q q more x a
  have four := g.four Q q
  by_contra! high
  have small : Q.card ≤ 3 := by
    by_contra! no
    have := g.two Q q (by omega) x a;omega
  have lt := h.less (x := x) (by
    intro R r v
    have e : R = Q := by
      by_contra n
      exact Finset.disjoint_left.mp (g.dis r q n) v a
    rw [e,k]
    have := counts Q b i
    omega) (by omega)
  omega

end ThreeEdges.Forest
