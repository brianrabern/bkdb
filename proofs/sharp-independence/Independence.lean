import BK9.IndependenceBound

/-! # A sharp independence bound above degree eight

The public versions use Mathlib's independence number. The constructive
statement underneath them gives a finite independent set witnessing the bound.
-/

namespace BK9

/-- Every finite graph with maximum degree at most D and no D-clique
has an independent set of size at least n/(D-1), for every D ≥ 9. -/
theorem sharp_independence {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {D : ℕ} (hD : 9 ≤ D)
    (degree : ∀ v, G.degree v ≤ D) (free : G.CliqueFree D) :
    Fintype.card V ≤ (D - 1) * G.indepNum := by
  classical
  have hm : D - 1 + 1 = D := by omega
  obtain ⟨J, hJ, hn⟩ := independence_bound G (m := D - 1) (by omega)
    (by rwa [hm]) (by rwa [hm])
  have hi : G.IsIndepSet (J : Set V) := fun x hx y hy _ => hJ x hx y hy
  exact hn.trans (Nat.mul_le_mul_left _ hi.card_le_indepNum)

/-- The finite-type formulation needs no decidability assumptions. -/
theorem independence_finite {V : Type*} [Finite V] (G : SimpleGraph V)
    {D : ℕ} (hD : 9 ≤ D) (degree : ∀ v, (G.neighborSet v).ncard ≤ D)
    (free : G.CliqueFree D) :
    Nat.card V ≤ (D - 1) * G.indepNum := by
  classical
  let := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card]
  apply sharp_independence G hD _ free
  intro v
  have h := degree v
  rwa [SimpleGraph.ncard_neighborSet] at h

end BK9

/-! # Equality and the threshold

The complete graph on D−1 vertices gives equality. At degree eight we
compute the elementary local facts for a five-cycle, and lift these to
the graph obtained by replacing each cycle vertex by a triangle.
-/
namespace BK9
open Finset SimpleGraph

theorem equality_example {D : ℕ} (hD : 9 ≤ D) :
    let G : SimpleGraph (Fin (D - 1)) := ⊤
    (∀ x, G.degree x ≤ D) ∧ G.CliqueFree D ∧
      Fintype.card (Fin (D - 1)) = (D - 1) * G.indepNum := by
  intro G
  have d : ∀ x, G.degree x ≤ D := fun x =>
    (degree_lt_card_verts (G := G) x).le.trans (by simp)
  have f : G.CliqueFree D := cliqueFree_of_card_lt (by rw [Fintype.card_fin]; omega)
  refine ⟨d, f, le_antisymm (sharp_independence G hD d f) ?_⟩
  obtain ⟨S,q⟩ := exists_isNIndepSet_indepNum (G := G)
  have h : S.card ≤ 1 := card_le_one.mpr fun x hx y hy => by
    by_contra ne
    exact q.isIndepSet hx hy ne (by exact ne)
  rw [q.card_eq] at h
  simpa using (Nat.mul_le_mul_left (D-1) h)

private def near (x y : Fin 5) : Prop := x = y ∨ x + 1 = y ∨ y + 1 = x

private instance : DecidableRel near := fun a b => by unfold near; infer_instance

def cycleTriangles : SimpleGraph (Fin 5 × Fin 3) where
  Adj x y := x ≠ y ∧ near x.1 y.1
  symm := by
    constructor
    rintro x y ⟨ne,e|e|e⟩
    · exact ⟨ne.symm, Or.inl e.symm⟩
    · exact ⟨ne.symm, Or.inr (Or.inr e)⟩
    · exact ⟨ne.symm, Or.inr (Or.inl e)⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel cycleTriangles.Adj := fun x y =>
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

set_option maxHeartbeats 1500000 in
theorem degree_eight_example :
    (∀ v, cycleTriangles.degree v = 8) ∧ cycleTriangles.CliqueFree 8 ∧
    7 * cycleTriangles.indepNum < Fintype.card (Fin 5 × Fin 3) := by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · intro S q
    have h : (S.image Prod.fst).card ≤ 2 := by
      apply small_projection _ near
      · intro a ha b hb ab
        obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
        obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
        exact (q.isClique hx hy (fun e => ab (congrArg Prod.fst e))).2
      · decide +kernel
    have u : S ⊆ (S.image Prod.fst) ×ˢ (univ : Finset (Fin 3)) :=
      fun x hx => mem_product.mpr ⟨mem_image_of_mem _ hx,mem_univ _⟩
    have z := card_le_card u
    rw [q.card_eq,card_product,card_univ,Fintype.card_fin] at z
    omega
  · obtain ⟨S,q⟩ := exists_isNIndepSet_indepNum (G := cycleTriangles)
    have inj : Set.InjOn Prod.fst (↑S : Set (Fin 5 × Fin 3)) := by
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
    omega

end BK9
