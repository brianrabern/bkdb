import BK9.IndependenceBound

/-! # Independence bounds with a prescribed degree gap

The public versions use Mathlib's independence number. The existential
statement underneath them gives a finite independent set witnessing the bound.
-/

namespace BK9

/-- Gap version. The case g = 1 is the original sharp independence theorem. -/
theorem sharp_independence_gap {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {D g : ℕ} (hg : 1 ≤ g) (hD : 6 * g + 3 ≤ D)
    (degree : ∀ v, G.degree v ≤ D) (free : G.CliqueFree (D - g + 1)) :
    Fintype.card V ≤ (D - g) * G.indepNum := by
  classical
  obtain ⟨J, hJ, hn⟩ := independence_bound_gap G (m := D - g) hg (by omega)
    (by rwa [Nat.sub_add_cancel (by omega : g ≤ D)]) free
  have hi : G.IsIndepSet (J : Set V) := fun x hx y hy _ => hJ x hx y hy
  exact hn.trans (Nat.mul_le_mul_left _ hi.card_le_indepNum)

/-- A bound without a gap parameter. The second term is ⌈(5D+3)/6⌉. -/
theorem independence_clique_degree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {D : ℕ} (hD : 9 ≤ D)
    (degree : ∀ v, G.degree v ≤ D) :
    Fintype.card V ≤ max G.cliqueNum ((5 * D + 8) / 6) * G.indepNum := by
  classical
  let m := max G.cliqueNum ((5 * D + 8) / 6)
  let g := max 1 (D - m)
  have lower : (5 * D + 8) / 6 ≤ m := le_max_right _ _
  have free : G.CliqueFree (m + 1) := by
    intro S hS
    have h := hS.isClique.card_le_cliqueNum.trans (show G.cliqueNum ≤ m from le_max_left _ _)
    rw [hS.card_eq] at h
    omega
  obtain ⟨J, hJ, hn⟩ := independence_bound_gap G (m := m) (g := g) (le_max_left _ _)
    (by unfold g; omega) (fun v => (degree v).trans (by unfold g; omega)) free
  have hi : G.IsIndepSet (J : Set V) := fun x hx y hy _ => hJ x hx y hy
  exact hn.trans (Nat.mul_le_mul_left _ hi.card_le_indepNum)

/-- Every finite graph with maximum degree at most D and no D-clique
has an independent set of size at least n/(D-1), for every D ≥ 9. -/
theorem sharp_independence {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {D : ℕ} (hD : 9 ≤ D)
    (degree : ∀ v, G.degree v ≤ D) (free : G.CliqueFree D) :
    Fintype.card V ≤ (D - 1) * G.indepNum := by
  exact sharp_independence_gap G (g := 1) le_rfl hD degree (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ D)])

/-- The sharp gap bound on any finite type, without decidability assumptions. -/
theorem independence_gap_finite {V : Type*} [Finite V] (G : SimpleGraph V)
    {D g : ℕ} (hg : 1 ≤ g) (hD : 6 * g + 3 ≤ D)
    (degree : ∀ v, (G.neighborSet v).ncard ≤ D) (free : G.CliqueFree (D - g + 1)) :
    Nat.card V ≤ (D - g) * G.indepNum := by
  classical
  let := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card]
  apply sharp_independence_gap G hg hD _ free
  intro v
  have h := degree v
  rwa [SimpleGraph.ncard_neighborSet] at h

/-- The finite-type formulation at gap one. -/
theorem independence_finite {V : Type*} [Finite V] (G : SimpleGraph V)
    {D : ℕ} (hD : 9 ≤ D) (degree : ∀ v, (G.neighborSet v).ncard ≤ D)
    (free : G.CliqueFree D) :
    Nat.card V ≤ (D - 1) * G.indepNum := by
  exact independence_gap_finite G (g := 1) le_rfl hD degree
    (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ D)])

end BK9

/-! # Equality and the threshold

The complete graph on D−g vertices gives equality at each gap.
Blowing up a five-cycle gives a lower bound on the degree threshold for every gap.
-/
namespace BK9
open Finset SimpleGraph

theorem gap_equality {D g : ℕ} (hg : 1 ≤ g) (hD : 6 * g + 3 ≤ D) :
    let G : SimpleGraph (Fin (D - g)) := ⊤
    (∀ x, G.degree x ≤ D) ∧ G.CliqueFree (D - g + 1) ∧
      Fintype.card (Fin (D - g)) = (D - g) * G.indepNum := by
  intro G
  have d : ∀ x, G.degree x ≤ D := fun x =>
    (degree_lt_card_verts (G := G) x).le.trans (by simp)
  have f : G.CliqueFree (D - g + 1) := cliqueFree_of_card_lt (by rw [Fintype.card_fin]; omega)
  refine ⟨d, f, le_antisymm (sharp_independence_gap G hg hD d f) ?_⟩
  obtain ⟨S,q⟩ := exists_isNIndepSet_indepNum (G := G)
  have h : S.card ≤ 1 := card_le_one.mpr fun x hx y hy => by
    by_contra ne
    exact q.isIndepSet hx hy ne (by exact ne)
  rw [q.card_eq] at h
  simpa using (Nat.mul_le_mul_left (D-g) h)

theorem equality_example {D : ℕ} (hD : 9 ≤ D) :
    let G : SimpleGraph (Fin (D - 1)) := ⊤
    (∀ x, G.degree x ≤ D) ∧ G.CliqueFree D ∧
      Fintype.card (Fin (D - 1)) = (D - 1) * G.indepNum := by
  simpa only [Nat.sub_add_cancel (show 1 ≤ D by omega)] using gap_equality (g := 1) le_rfl hD

private def near (x y : Fin 5) : Prop := x = y ∨ x + 1 = y ∨ y + 1 = x

private instance : DecidableRel near := fun a b => by unfold near; infer_instance

def cycleBlowup (r : ℕ) : SimpleGraph (Fin 5 × Fin r) where
  Adj x y := x ≠ y ∧ near x.1 y.1
  symm := by
    constructor
    rintro x y ⟨ne,e|e|e⟩
    · exact ⟨ne.symm, Or.inl e.symm⟩
    · exact ⟨ne.symm, Or.inr (Or.inr e)⟩
    · exact ⟨ne.symm, Or.inr (Or.inl e)⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

abbrev cycleTriangles := cycleBlowup 3

instance (r : ℕ) : DecidableRel (cycleBlowup r).Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧ near x.1 y.1))

private theorem small_projection (S : Finset (Fin 5)) (rel : Fin 5 → Fin 5 → Prop)
    (h : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → rel a b)
    (ht : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → rel a b → rel a c → ¬ rel b c) :
    S.card ≤ 2 := by
  by_contra! big
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < S.card)
  obtain ⟨b,hb,ba⟩ := exists_mem_ne (by omega : 1 < S.card) a
  obtain ⟨c,hc,n⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a,b} : Finset _).card < S.card by
      rw [card_insert_of_notMem (by simp [ba.symm]),card_singleton]; omega)
  simp only [mem_insert,mem_singleton,not_or] at n
  exact ht a b c ba.symm (Ne.symm n.1) (Ne.symm n.2) (h a ha b hb ba.symm)
    (h a ha c hc (Ne.symm n.1)) (h b hb c hc (Ne.symm n.2))

/-- The blow-up C₅[K_{2g + 1}] rules out a threshold as low as 6g + 2. -/
theorem gap_obstruction (g : ℕ) :
    let G := cycleBlowup (2 * g + 1)
    (∀ v, G.degree v = 6 * g + 2) ∧ G.CliqueFree (5 * g+3) ∧
    (5 * g + 2) * G.indepNum < Fintype.card (Fin 5 × Fin (2 * g + 1)) := by
  intro G
  refine ⟨?_, ?_, ?_⟩
  · intro v
    have hnear : ∀ i : Fin 5, (univ.filter (near i)).card = 3 := by decide +kernel
    have eq : insert v (G.neighborFinset v) =
        (univ.filter (near v.1)) ×ˢ (univ : Finset (Fin (2 * g + 1))) := by
      ext x
      simp only [mem_insert, SimpleGraph.mem_neighborFinset, mem_product, mem_filter,
        mem_univ, true_and, and_true]
      change (x = v ∨ v ≠ x ∧ near v.1 x.1) ↔ near v.1 x.1
      by_cases h : x = v
      · subst x
        exact iff_of_true (.inl rfl) (.inl rfl)
      · simp [h, Ne.symm h]
    have hc := congrArg Finset.card eq
    rw [card_insert_of_notMem (by simp), G.card_neighborFinset_eq_degree,
      card_product, hnear, card_univ, Fintype.card_fin] at hc
    omega
  · intro S q
    have h : (S.image Prod.fst).card ≤ 2 := by
      apply small_projection _ near
      · intro a ha b hb ab
        obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
        obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
        exact (q.isClique hx hy (fun e => ab (congrArg Prod.fst e))).2
      · decide +kernel
    have u : S ⊆ (S.image Prod.fst) ×ˢ (univ : Finset (Fin (2 * g + 1))) :=
      fun x hx => mem_product.mpr ⟨mem_image_of_mem _ hx,mem_univ _⟩
    have z := card_le_card u
    rw [q.card_eq,card_product,card_univ,Fintype.card_fin] at z
    have := Nat.mul_le_mul_right (2 * g + 1) h
    omega
  · obtain ⟨S,q⟩ := exists_isNIndepSet_indepNum (G := G)
    have inj : Set.InjOn Prod.fst (↑S : Set (Fin 5 × Fin (2 * g + 1))) := by
      intro x hx y hy e
      by_contra ne
      exact q.isIndepSet hx hy ne ⟨ne,Or.inl e⟩
    have h : (S.image Prod.fst).card ≤ 2 := by
      apply small_projection _ (fun a b => ¬ near a b)
      · intro a ha b hb ab
        obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
        obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
        have ne : x ≠ y := fun e => ab (congrArg Prod.fst e)
        exact fun e => q.isIndepSet hx hy ne ⟨ne,e⟩
      · decide +kernel
    rw [card_image_of_injOn inj,q.card_eq] at h
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    have := Nat.mul_le_mul_left (5 * g + 2) h
    rw [Nat.mul_two] at this
    omega

theorem degree_eight_example :
    (∀ v, cycleTriangles.degree v = 8) ∧ cycleTriangles.CliqueFree 8 ∧
    7 * cycleTriangles.indepNum < Fintype.card (Fin 5 × Fin 3) :=
  gap_obstruction 1

end BK9
