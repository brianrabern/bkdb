import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic

/-! # Counterexamples to the weighted 5/6 bound

Take the join of h singleton vertices, a copies of the complement of a five-cycle
and b independent pairs. The permutation σ cycles each block. The pairs {x, σ x}
give a fractional colouring, and weighting fixed points twice gives the matching
lower bound.
-/
namespace BK9.WeightedGap
open Finset SimpleGraph

/-- A fractional colouring of unit demand with real coefficients. -/
def Cover {V : Type} [DecidableEq V] (G : SimpleGraph V) (c : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (S : I → Finset V) (p : I → ℝ),
    (∀ i, G.IsIndepSet ↑(S i)) ∧ (∀ i, 0 ≤ p i) ∧ (∑ i, p i) ≤ c ∧
    ∀ v, 1 ≤ ∑ i, if v ∈ S i then p i else 0

/-- Weak duality in the form needed to check the obstruction. -/
theorem cover_bound {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {c : ℝ} (h : Cover G c) (w : V → ℕ) (k : ℕ)
    (hw : ∀ S : Finset V, G.IsIndepSet ↑S → ∑ x ∈ S, w x ≤ k) :
    ((∑ x, w x : ℕ) : ℝ) ≤ k*c := by
  obtain ⟨I,fi,S,p,ind,pos,cost,cov⟩ := h
  calc
    _ = ∑ x, (w x : ℝ) := by push_cast; rfl
    _ ≤ ∑ x, ∑ i, if x ∈ S i then (w x : ℝ)*p i else 0 := by
      refine sum_le_sum fun x _ => ?_
      simpa [mul_sum, mul_ite] using mul_le_mul_of_nonneg_left (cov x) (Nat.cast_nonneg (α := ℝ) (w x))
    _ ≤ ∑ i, (k : ℝ)*p i := by
      rw [sum_comm]
      apply sum_le_sum
      intro i _
      rw [sum_ite_mem, univ_inter, ← sum_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hw _ (ind i)) (pos i)
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left cost (by positivity)

abbrev Vertex (h a b : ℕ) := Fin h ⊕ ((Fin a × Fin 5) ⊕ (Fin b × Bool))
variable {h a b : ℕ}

def step : Vertex h a b → Vertex h a b
  | .inl u => .inl u
  | .inr (.inl (i,x)) => .inr (.inl (i,x+1))
  | .inr (.inr (i,x)) => .inr (.inr (i,!x))

def back : Vertex h a b → Vertex h a b
  | .inl u => .inl u
  | .inr (.inl (i,x)) => .inr (.inl (i,x-1))
  | .inr (.inr (i,x)) => .inr (.inr (i,!x))

@[simp] theorem step_back (x : Vertex h a b) : step (back x) = x := by
  rcases x with u|⟨i,x⟩|⟨i,x⟩ <;> simp [step,back]
@[simp] theorem back_step (x : Vertex h a b) : back (step x) = x := by
  rcases x with u|⟨i,x⟩|⟨i,x⟩ <;> simp [step,back]

def graph (h a b : ℕ) : SimpleGraph (Vertex h a b) where
  Adj x y := x ≠ y ∧ step x ≠ y ∧ step y ≠ x
  symm := by constructor; rintro x y ⟨ne,h₁,h₂⟩; exact ⟨ne.symm,h₂,h₁⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel (graph h a b).Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧ step x ≠ y ∧ step y ≠ x))

def weight : Vertex h a b → ℕ
  | .inl _ => 2
  | .inr _ => 1

theorem total : (∑ x : Vertex h a b, weight x) = 2*h + 5*a + 2*b := by
  simp [Fintype.sum_sum_type, weight]; omega

theorem order : Fintype.card (Vertex h a b) = h + 5*a + 2*b := by
  simp [Vertex]; omega

theorem clique_bound (S : Finset (Vertex h a b)) (hc : (graph h a b).IsClique ↑S) :
    S.card ≤ h + 2*a + b := by
  have block {T : Type} [Fintype T] (f : T → Vertex h a b)
      (s : T → T) (inj : Function.Injective s) (ne : ∀ t, s t ≠ t)
      (fi : Function.Injective f) (eq : ∀ t, step (f t) = f (s t)) :
      2 * (∑ x : T, if f x ∈ S then 1 else 0 : ℕ) ≤ Fintype.card T := by
    classical
    let B := univ.filter fun x => f x ∈ S
    have dis : Disjoint B (B.image s) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      obtain ⟨y,hyB,rfl⟩ := mem_image.mp hy
      exact (hc (show f y ∈ S from (mem_filter.mp hyB).2) (show f (s y) ∈ S from (mem_filter.mp hx).2)
        (fun e => ne y (fi e.symm))).2.1 (eq y)
    have p := card_le_univ (B ∪ B.image s)
    rw [card_union_of_disjoint dis,card_image_of_injective _ inj] at p
    rw [sum_boole,Nat.cast_id,two_mul]
    exact p
  have one : (∑ i : Fin h, if Sum.inl i ∈ S then 1 else 0 : ℕ) ≤ h := by
    rw [sum_boole, Nat.cast_id]; simpa using card_le_univ (univ.filter fun i : Fin h => Sum.inl i ∈ S)
  have five : (∑ i : Fin a, ∑ x : Fin 5, if Sum.inr (.inl (i,x)) ∈ S then 1 else 0 : ℕ) ≤ a * 2 := by
    conv_rhs => rw [← Fintype.card_fin a, ← card_univ, ← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro i _
    have h₁ := block (fun x : Fin 5 => .inr (.inl (i,x))) (· + 1)
      (fun _ _ e => add_right_cancel e) (by decide +kernel) (by intro x y; simp) (fun _ => rfl)
    rw [Fintype.card_fin] at h₁
    omega
  have pair : (∑ i : Fin b, ∑ x : Bool, if Sum.inr (.inr (i,x)) ∈ S then 1 else 0 : ℕ) ≤ b * 1 := by
    conv_rhs => rw [← Fintype.card_fin b, ← card_univ, ← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro i _
    have h₁ := block (fun x : Bool => .inr (.inr (i,x))) Bool.not
      (by intro x y; simp) (by decide +kernel) (by intro x y; simp) (fun _ => rfl)
    rw [Fintype.card_bool] at h₁
    omega
  have count : S.card = ∑ x : Vertex h a b, if x ∈ S then 1 else 0 := by simp
  rw [count, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  omega

theorem two (S : Finset (Vertex h a b)) (hi : (graph h a b).IsIndepSet ↑S) :
    ∑ x ∈ S, weight x ≤ 2 := by
  have near : ∀ x ∈ S, ∀ y ∈ S, y = x ∨ y = step x ∨ y = back x := by
    intro x hx y hy
    by_cases e : y = x
    · exact .inl e
    by_cases f : y = step x
    · exact .inr (.inl f)
    have g : step y = x := by
      by_contra g
      exact hi hx hy (Ne.symm e) ⟨Ne.symm e,Ne.symm f,g⟩
    rw [← g,back_step]; simp
  by_cases heavy : ∃ i, Sum.inl i ∈ S
  · obtain ⟨i,hi⟩ := heavy
    have eq : S = {Sum.inl i} := by
      ext x
      exact ⟨fun hx => by simpa [step,back] using near _ hi _ hx,
        fun hx => (mem_singleton.mp hx).symm ▸ hi⟩
    simp [eq,weight]
  have ones : ∀ x ∈ S, weight x = 1 := by
    rintro (i|x) hx
    · exact (heavy ⟨i,hx⟩).elim
    · rfl
  rw [sum_const_nat ones, mul_one]
  by_cases pos : S.Nonempty
  · obtain ⟨x,hx⟩ := pos
    by_cases aux : step x ∈ S
    · have sub : S ⊆ {x,step x} := by
        intro y hy
        simp only [mem_insert,mem_singleton]
        rcases near x hx y hy with e|e|e
        · exact .inl e
        · exact .inr e
        subst y
        rcases x with u|⟨i,x⟩|⟨i,x⟩
        · exact .inl rfl
        · have ok : ∀ z : Fin 5, z+1 ≠ z-1 ∧ z+1+1 ≠ z-1 ∧ z-1+1 ≠ z+1 := by decide +kernel
          exact (hi aux hy (by simpa [step,back] using (ok x).1)
            ⟨by simpa [step,back] using (ok x).1, by simpa [step,back] using (ok x).2.1,
              by simp [step,back]⟩).elim
        · exact .inr rfl
      exact (card_le_card sub).trans (card_le_two)
    · have sub : S ⊆ {x,back x} := by
        intro y hy
        rcases near x hx y hy with e|e|e
        · simp [e]
        · exact (aux (e ▸ hy)).elim
        · simp [e]
      exact (card_le_card sub).trans (card_le_two)
  · simp [not_nonempty_iff_eq_empty.mp pos]


private theorem incident (x : Vertex h a b) :
    1 ≤ ∑ i : Vertex h a b, if x ∈ ({i,step i} : Finset _) then (weight i : ℝ)/2 else 0 := by
  let f := fun i => if x ∈ ({i,step i} : Finset _) then (weight i : ℝ)/2 else 0
  have sub := sum_le_sum_of_subset_of_nonneg (f := f) (subset_univ ({x,back x} : Finset _))
    (by intro i _ _; unfold f; split <;> positivity)
  refine le_trans ?_ sub
  rcases x with u|⟨i,x⟩|⟨i,x⟩
  · norm_num [f,back,weight]
  · rw [sum_pair (by simp [back]; exact (show ∀ t : Fin 5, t ≠ t-1 by decide +kernel) x)]
    simp [f]
    norm_num [weight,back]
  · rw [sum_pair (by simp [back])]
    simp [f]
    norm_num [weight,back]

/-- The exhibited independent sets attain the dual lower bound exactly. -/
theorem exact_cost (c : ℝ) :
    Cover (graph h a b) c ↔ ((2*h+5*a+2*b : ℕ) : ℝ) / 2 ≤ c := by
  constructor
  · intro hc
    have t := cover_bound hc weight 2 two
    rw [total] at t
    norm_num at t
    push_cast
    linarith
  · intro hc
    refine ⟨Vertex h a b, inferInstance, fun i => {i,step i}, fun i => (weight i : ℝ)/2,
      ?_, fun _ => by positivity, ?_, incident⟩
    · intro i x hx y hy ne adj
      rcases mem_insert.mp hx with rfl|hx <;> rcases mem_insert.mp hy with hy|hy
      · exact ne hy.symm
      · exact adj.2.1 (mem_singleton.mp hy).symm
      · subst y; exact adj.2.2 (mem_singleton.mp hx).symm
      · exact ne ((mem_singleton.mp hx).trans (mem_singleton.mp hy).symm)
    · rw [← sum_div, ← Nat.cast_sum, total]
      exact hc

/-- Each five-cycle uses three units of the difference between order and
clique number. Independent pairs supply the remainder. -/
def cycles (g : ℕ) := (g+1)/3
def pairs (g : ℕ) := (g+1)%3
def core (D g : ℕ) := D + 1 - 5 * cycles g - 2 * pairs g

theorem parameters {D g : ℕ} (hg : 2 ≤ g) (hd : 6*g+3 ≤ D) :
    1 ≤ core D g ∧ core D g + 5 * cycles g + 2 * pairs g = D + 1 ∧
    core D g + 2 * cycles g + pairs g = D-g ∧
    2 * core D g + 5 * cycles g + 2 * pairs g = 2*(D-g) + cycles g := by
  unfold core cycles pairs; omega

abbrev ExampleV (D g : ℕ) := Vertex (core D g) (cycles g) (pairs g)
abbrev exampleGraph (D g : ℕ) := graph (core D g) (cycles g) (pairs g)

/-- The weighted and fractional versions fail at every gap from two on,
even for weights drawn from {1,2}. The final equivalence gives the exact cost. -/
theorem obstruction {D g : ℕ} (hg : 2 ≤ g) (hd : 6*g+3 ≤ D) :
    let G := exampleGraph D g
    Fintype.card (ExampleV D g) = D+1 ∧
    (∀ v, G.degree v ≤ D) ∧ G.CliqueFree (D-g+1) ∧
    (∃ w : ExampleV D g → ℕ, (∀ v, w v = 1 ∨ w v = 2) ∧
      ∀ S : Finset _, G.IsIndepSet ↑S → (D-g) * (∑ x ∈ S, w x) < ∑ x, w x) ∧
    ¬ Cover G (D-g : ℕ) ∧
    (∀ c : ℝ, Cover G c ↔ ((D-g : ℕ) : ℝ) + (((g+1)/3 : ℕ) : ℝ)/2 ≤ c) := by
  intro G
  obtain ⟨_,ord,cl,tot⟩ := parameters hg hd
  have card : Fintype.card (ExampleV D g) = D+1 := order.trans ord
  have exactC : ∀ c : ℝ, Cover G c ↔ ((D-g : ℕ) : ℝ) + (cycles g : ℝ)/2 ≤ c := by
    intro c
    unfold G exampleGraph
    rw [exact_cost,tot,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    constructor <;> intro e <;> linarith
  refine ⟨card, fun v => ?_, ?_, ⟨weight,?_,?_⟩,?_,exactC⟩
  · exact Nat.le_of_lt_succ ((degree_lt_card_verts (G := G) v).trans_eq card)
  · intro S hs
    have := clique_bound S hs.isClique
    rw [hs.card_eq] at this
    omega
  · rintro (v|v) <;> simp [weight]
  · intro S hs
    have up := Nat.mul_le_mul_left (D-g) (two S hs)
    rw [total,tot]
    exact up.trans_lt (by have : 0 < cycles g := by unfold cycles; omega
                          omega)
  · rw [exactC]
    have pos : 0 < cycles g := by unfold cycles; omega
    have : 0 < (cycles g : ℝ) := by exact_mod_cast pos
    linarith

end BK9.WeightedGap
