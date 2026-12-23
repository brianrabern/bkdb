import FractionalGap.Examples

/-! # Regular counterexamples

Replace every vertex with two copies. For each pair of distinct original vertices,
put a matching between the two fibres, parallel for an edge and crossed for
a nonedge. The graph on either side is unchanged.
-/

namespace BK9.WeightedGap
open Finset SimpleGraph

variable {V : Type} (G : SimpleGraph V)

def liftGraph : SimpleGraph (Bool × V) where
  Adj x y := x.2 ≠ y.2 ∧ (x.1 = y.1 ↔ G.Adj x.2 y.2)
  symm := by
    constructor
    rintro x y ⟨e,h⟩
    exact ⟨Ne.symm e, ⟨fun a => (h.mp a.symm).symm, fun a => (h.mpr a.symm).symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance [DecidableEq V] [DecidableRel G.Adj] : DecidableRel (liftGraph G).Adj :=
  fun x y => inferInstanceAs (Decidable (x.2 ≠ y.2 ∧ (x.1 = y.1 ↔ G.Adj x.2 y.2)))

theorem lift_degree [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (x : Bool × V) :
    (liftGraph G).degree x = Fintype.card V - 1 := by
  rw [← card_neighborFinset_eq_degree, ← card_univ, ← card_erase_of_mem (mem_univ x.2)]
  refine card_bij (fun y _ => y.2) ?_ ?_ ?_
  · intro y hy
    exact mem_erase.mpr ⟨Ne.symm ((mem_neighborFinset _ _ _).mp hy).1,mem_univ _⟩
  · rintro ⟨i,y⟩ hy ⟨j,z⟩ hz (e : y = z)
    subst z
    have a : x.1 = i ↔ G.Adj x.2 y := ((mem_neighborFinset _ _ _).mp hy).2
    have b : x.1 = j ↔ G.Adj x.2 y := ((mem_neighborFinset _ _ _).mp hz).2
    have ij : i = j := (show ∀ b i j : Bool, (b = i ↔ b = j) → i = j by decide +kernel)
      x.1 i j (a.trans b.symm)
    rw [ij]
  · intro y hy
    refine ⟨(if G.Adj x.2 y then x.1 else !x.1,y),
      (mem_neighborFinset _ _ _).mpr ⟨Ne.symm (mem_erase.mp hy).1,?_⟩,rfl⟩
    by_cases adj : G.Adj x.2 y <;> simp [adj]

variable {h a b : ℕ}

private theorem cross {x y : Bool × Vertex h a b}
    (e : (liftGraph (graph h a b)).Adj x y) (ne : x.1 ≠ y.1) :
    y.2 ∈ ({step x.2,back x.2} : Finset _) := by
  simp only [mem_insert,mem_singleton]
  by_cases t : step x.2 = y.2
  · exact .inl t.symm
  have r : step y.2 = x.2 := by
    by_contra f
    exact ne (e.2.mpr ⟨e.1,t,f⟩)
  exact .inr (by rw [← r,back_step])

theorem lift_clique (S : Finset (Bool × Vertex h a b))
    (cl : (liftGraph (graph h a b)).IsClique ↑S) :
    S.card ≤ max (h+2*a+b) 4 := by
  have inj : Set.InjOn Prod.snd (↑S : Set (Bool × Vertex h a b)) := by
    intro x hx y hy e
    by_contra ne
    exact (cl hx hy ne).1 e
  rw [← card_image_of_injOn inj]
  by_cases same : ∀ x ∈ S, ∀ y ∈ S, x.1 = y.1
  · refine le_max_of_le_left (clique_bound _ ?_)
    intro x hx y hy ne
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    exact (cl hu hv (fun e => ne (congrArg Prod.snd e))).2.mp (same u hu v hv)
  push Not at same
  obtain ⟨x,hx,y,hy,ne⟩ := same
  have sub : S.image Prod.snd ⊆ {step x.2,back x.2} ∪ {step y.2,back y.2} := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    by_cases e : x.1 = u.1
    · have f : y.1 ≠ u.1 := fun h => ne (e.trans h.symm)
      exact mem_union_right _ (cross (cl hy hu (fun h => f (congrArg Prod.fst h))) f)
    · exact mem_union_left _ (cross (cl hx hu (fun h => e (congrArg Prod.fst h))) e)
  exact le_max_of_le_right ((card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_le_two card_le_two)))

theorem lift_two (S : Finset (Bool × Vertex h a b))
    (ind : (liftGraph (graph h a b)).IsIndepSet ↑S) :
    (∑ x ∈ S, weight x.2) ≤ 4 := by
  have sides (i : Bool) : (∑ x : Vertex h a b, if (i,x) ∈ S then weight x else 0) ≤ 2 := by
    rw [← sum_filter]
    apply two
    intro x hx y hy ne adj
    simp only [Finset.mem_coe,mem_filter] at hx hy
    exact ind hx.2 hy.2
      (fun e => ne (congrArg Prod.snd e)) ⟨ne,iff_of_true rfl adj⟩
  have t := Nat.add_le_add (sides true) (sides false)
  rw [← univ_inter S, ← sum_ite_mem, Fintype.sum_prod_type, Fintype.sum_bool]
  exact t

set_option synthInstance.maxSize 256 in
/-- Regular graphs still violate both inequalities with strictly positive
weights on every vertex. -/
theorem regular_obstruction {D g : ℕ} (hg : 2 ≤ g) (hd : 6*g+3 ≤ D) :
    let G := liftGraph (exampleGraph D g)
    (∀ v, G.degree v = D) ∧ G.CliqueFree (D-g+1) ∧
    (∃ w : Bool × ExampleV D g → ℕ, (∀ v, w v = 1 ∨ w v = 2) ∧
      ∀ S : Finset _, G.IsIndepSet ↑S → (D-g) * (∑ x ∈ S, w x) < ∑ x, w x) ∧
    ¬ Cover G (D-g : ℕ) := by
  intro G
  obtain ⟨_,ord,cl,tot⟩ := parameters hg hd
  let w := fun v : Bool × ExampleV D g => weight v.2
  have pos : 0 < cycles g := by unfold cycles; omega
  have lb : (D-g)*4 < ∑ x, w x := by
    unfold w
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    simp only [total,tot]
    omega
  refine ⟨?_,?_,⟨w,?_,?_⟩,?_⟩
  · intro v
    rw [lift_degree,order,ord,Nat.add_sub_cancel]
  · intro S hs
    have up := lift_clique S hs.isClique
    rw [hs.card_eq] at up
    omega
  · rintro ⟨i,x|x⟩ <;> simp [w,weight]
  · intro S hs
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (lift_two S hs)) lb
  · intro cover
    have up := cover_bound cover w 4 lift_two
    have e : (∑ x, w x) ≤ 4 * (D-g) := by exact_mod_cast up
    omega

end BK9.WeightedGap
