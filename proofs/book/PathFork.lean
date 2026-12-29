import CommonHead
import MixedSlots

/-! # A choice of two heads, or a choice of two paths -/
namespace ThreeEdges.Slots.Layout
open Finset SimpleGraph BK9 BK9.V3
open scoped Classical
variable {V T : Type} [DecidableEq V] {H : Finset V} {G : SimpleGraph V}
    (L : Layout G H T) (fork : T → Bool)

noncomputable def play (k : T → Bool) (e : V × Bool) :=
  if h : ∃ p, L.tail p = e then
    let p := h.choose
    if fork p.1 then L.target (p.1,k p.1)
    else if p.2 = k p.1 then L.target p else (L.tail (p.1,!p.2)).1
  else L.fixed e

omit [DecidableEq V] in
theorem at_tail (k : T → Bool) (j : T) (i : Bool) :
    L.play fork k (L.tail (j,i)) =
      if fork j then L.target (j,k j)
      else if i = k j then L.target (j,i) else (L.tail (j,!i)).1 := by
  have h : ∃ p, L.tail p = L.tail (j,i) := ⟨_,rfl⟩
  rw [play,dite_eq_left h]
  simp only [L.inj h.choose_spec]

omit [DecidableEq V] in
theorem steady (k : T → Bool) (e) (h : e ∉ Set.range L.tail) :
    L.play fork k e = L.fixed e := dite_eq_right h

omit [DecidableEq V] in
theorem steady_else (k : T → Bool) (j : T) (i : Bool) (e)
    (a : e ≠ L.tail (j,i)) (b : e ≠ L.tail (j,!i)) :
    L.play fork (Function.update k j (!k j)) e = L.play fork k e := by
  classical
  by_cases m : e ∈ Set.range L.tail
  · obtain ⟨⟨r,l⟩,rfl⟩ := m
    have n : r ≠ j := by
      rintro rfl
      rcases (show l = i ∨ l = !i by cases l <;> cases i <;> decide) with rfl|h
      · contradiction
      exact b (by rw [h])
    rw [at_tail,at_tail,Function.update_of_ne n]
  rw [steady _ _ _ _ m,steady _ _ _ _ m]

def Allow (k : T → Bool) (s t : V × Bool) (z : V) :=
  ∃ j i, s = L.tail (j,i) ∧ t = L.tail (j,!i) ∧ (fork j = true ∨ i = k j) ∧
    (z = t.1 ∨ (fork j = true ∧ z = L.target (j,!k j)))

theorem choose [Fintype V] [Fintype T] {U : Finset V} {c₀ : V → ℕ}
    (sub : U ⊆ H) (k₀ : ∀ x ∈ U, c₀ x < 4)
    (idle : ∀ e, e.1 ∈ U → L.fixed e = e.1) (away : ∀ j, (L.tail j).1 ∉ U)
    (base : ∀ W ⊆ H, W.card = 5 → ¬CliqueOn G W)
    (distinct : ∀ j, fork j = true → ∀ i, L.target (j,!i) ≠ L.target (j,i))
    (cross : ∀ j i r, L.target (j,i) ≠ (L.tail (j,r)).1) :
    ∃ k, ∃ c : V → ℕ, (∀ x ∈ U, c x = c₀ x) ∧ (∀ x ∈ H, c x < 4) ∧
      Relax (L.play fork k) (L.Allow fork k) H c := by
  classical
  obtain ⟨k,_,best⟩ := exists_min_image univ (fun k => (fives H (L.play fork k)).card)
    ⟨fun _ => false,mem_univ _⟩
  have still (e : V × Bool) (h : e.1 ∈ U) : L.play fork k e = e.1 := by
    rw [L.steady fork k e (by rintro ⟨j,rfl⟩;exact away j h),idle e h]
  refine ⟨k,cover_keep sub k₀ still ?_⟩
  intro A sh W m dis
  obtain ⟨i,h⟩ := in_fives.mp m
  have hit : ∃ p, (L.tail p).1 ∈ W := by
    by_contra! miss
    have old (e : V × Bool) (l : e.1 ∈ W) : G.Adj e.1 (L.play fork k e) := by
      have free : e ∉ Set.range L.tail := by rintro ⟨p,rfl⟩;exact miss _ l
      have ne := (h.inside l).2
      rw [L.steady fork k e free] at ne ⊢
      exact (L.old e free).resolve_left ne.symm
    apply base W i h.1
    intro x a y b n
    rcases (h.2 x a y b n).2 with ⟨r,l⟩|⟨r,l⟩
    · exact l ▸ old (x,r) a
    exact l ▸ (old (y,r) b).symm
  obtain ⟨⟨j,r⟩,a⟩ := hit
  let l := Function.update k j (!k j)
  have diff : l j = !k j := Function.update_self ..
  by_cases p : fork j = true
  · have d : Fork (L.play fork k) (L.play fork l) (L.tail (j,r)) (L.tail (j,!r)) := by
      refine ⟨by simp [at_tail,p],by simp [at_tail,p],?_,?_,L.steady_else fork k j r⟩
      · simpa [at_tail,p,diff] using distinct j p (k j)
      simpa [at_tail,p,diff] using cross j (!k j) r
    exact d.repair m a sh dis (best l (mem_univ _)) ⟨j,r,rfl,rfl,.inl p,.inl rfl⟩
      ⟨j,r,rfl,rfl,.inl p,.inr ⟨p,by simp [at_tail,p,diff]⟩⟩
  have d : Swing (L.play fork k) (L.play fork l) (L.tail (j,k j)) (L.tail (j,!k j)) :=
    ⟨by simp [at_tail,p],by simp [at_tail,p,diff],L.steady_else fork k j (k j)⟩
  refine d.repair m ?_ sh dis (best l (mem_univ _)) ⟨j,k j,rfl,rfl,.inr rfl,.inl rfl⟩
  by_cases e : r = k j
  · rwa [← e]
  have eq : (!r) = k j := by cases r <;> cases z : k j <;> simp_all
  have u := (h.inside a).1
  rwa [at_tail,ite_eq_right p,ite_eq_right e,eq] at u


/-- The two tests at a fork are symmetric. At a path the colour
of one tail is absent from the row at the other tail, or that
row has a repeated colour. -/
def Won (mode : Bool) (x y u v : V) (c : V → ℕ) :=
  if mode then
    c x = c y ∨ c u = c v ∨ (c u ≠ c x ∧ c u ≠ c y) ∨ (c v ≠ c x ∧ c v ≠ c y)
  else
    c y = c u ∨ c x = c v ∨ (c x ≠ c y ∧ c x ≠ c u) ∨ (c y ≠ c x ∧ c y ≠ c v)

theorem solve [Fintype V] [Fintype T] {U : Finset V} {c₀ : V → ℕ}
    (sub : U ⊆ H) (k₀ : ∀ x ∈ U, c₀ x < 4)
    (idle : ∀ e, e.1 ∈ U → L.fixed e = e.1) (away : ∀ j, (L.tail j).1 ∉ U)
    (base : ∀ W ⊆ H, W.card = 5 → ¬CliqueOn G W)
    (distinct : ∀ j, fork j = true → ∀ i, L.target (j,!i) ≠ L.target (j,i))
    (cross : ∀ j i r, L.target (j,i) ≠ (L.tail (j,r)).1)
    (apart : ∀ j, (L.tail (j,false)).1 ≠ (L.tail (j,true)).1)
    (tails : ∀ j i, (L.tail (j,i)).1 ∈ H) (heads : ∀ j i, L.target (j,i) ∈ H) :
    ∃ c : V → ℕ, (∀ x ∈ U, c x = c₀ x) ∧ (∀ x ∈ H, c x < 4) ∧ (∀ x ∈ H, ∀ y ∈ H, G.Adj x y → c x ≠ c y) ∧
      ∀ j, Won (fork j) (L.tail (j,false)).1 (L.tail (j,true)).1
        (L.target (j,false)) (L.target (j,true)) c := by
  obtain ⟨k,c,keep,b,p⟩ := L.choose fork sub k₀ idle away base distinct cross
  let f := L.play fork k
  have fixed (e : V × Bool) (u : e ∉ Set.range L.tail) (a : e.1 ∈ H)
      (m : L.fixed e ∈ H) (n : e.1 ≠ L.fixed e) : c e.1 ≠ c (L.fixed e) := by
    rw [← L.steady fork k e u] at m n ⊢
    intro eq
    obtain ⟨s,t,z,⟨j,i,rfl,rfl,_⟩,r,_⟩ := p e a m n eq
    exact u (r.elim (fun v => ⟨_,v.symm⟩) (fun v => ⟨_,v.symm⟩))
  refine ⟨c,keep,b,?_,fun j => ?_⟩
  · intro x a y m g
    obtain ⟨e,u,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := L.covers x a y m g
    · exact fixed _ u a m g.ne
    exact (fixed _ u m a g.ne.symm).symm
  let X := fun i => (L.tail (j,i)).1
  let Z := fun i => L.target (j,i)
  change Won (fork j) (X false) (X true) (Z false) (Z true) c
  have neq (i) : X i ≠ X (!i) := by
    cases i
    · exact apart j
    exact (apart j).symm
  have step (i) (eq : c (X i) = c (f (L.tail (j,i)))) :
      Won (fork j) (X false) (X true) (Z false) (Z true) c := by
    have inc : f (L.tail (j,i)) ∈ H ∧ (L.tail (j,i)).1 ≠ f (L.tail (j,i)) := by
      unfold f
      rw [at_tail]
      split
      · exact ⟨heads _ _,(cross _ _ _).symm⟩
      split
      · exact ⟨heads _ _,(cross _ _ _).symm⟩
      exact ⟨tails _ _,neq i⟩
    obtain ⟨s,t,z,⟨l,r,rfl,rfl,o,v⟩,e,_,_,_,y,w⟩ := p _ (tails j i) inc.1 inc.2 eq
    have same : j = l := e.elim (fun h => congrArg Prod.fst (L.inj h))
      (fun h => congrArg Prod.fst (L.inj h))
    subst l
    rw [at_tail] at w
    rcases v with rfl|⟨m,rfl⟩
    · change c (X r) = c (X (!r)) at y
      by_cases m : fork j = true
      · rw [Won,ite_eq_left m]
        left
        cases r
        · exact y
        exact y.symm
      have u := o.resolve_left m
      rw [ite_eq_right m,ite_eq_left u] at w
      change c (X r) = c (Z r) at w
      rw [Won,ite_eq_right m]
      cases r
      · exact .inl (y.symm.trans w)
      exact .inr (.inl (y.symm.trans w))
    rw [ite_eq_left m] at w
    have l : c (Z (!k j)) = c (Z (k j)) := y.symm.trans w
    rw [Won,ite_eq_left m]
    right; left
    cases a : k j <;> rw [a] at l
    · exact l.symm
    exact l
  by_contra no
  have d (i) : c (X i) ≠ c (f (L.tail (j,i))) := fun e => no (step i e)
  have a := d false
  have u := d true
  unfold f at a u
  rw [at_tail] at a u
  apply no
  unfold Won X Z
  unfold X at a u
  cases h : fork j <;> cases l : k j <;> simp only [h,l,Bool.not_true,Bool.not_false,
    Bool.true_eq_false,Bool.false_eq_true,ite_true,ite_false] at a u ⊢
  · exact .inr (.inr (.inl ⟨u.symm,a⟩))
  · exact .inr (.inr (.inr ⟨a.symm,u⟩))
  · exact .inr (.inr (.inl ⟨a.symm,u.symm⟩))
  exact .inr (.inr (.inr ⟨a.symm,u.symm⟩))

end ThreeEdges.Slots.Layout
