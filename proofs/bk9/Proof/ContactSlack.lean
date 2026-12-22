import ContactSlots
import PrivateEquality

/-! # X §2. Cycle requests with a single private position -/

namespace BK9.V3.Static
open Finset SimpleGraph Requests
variable {V R L : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A D C : Finset V} {rows : R → Finset V} {v x y : V}

variable [Finite R] [DecidableEq R]

theorem select_short (d : R → ℕ) (inside : ∀ r, rows r ⊆ D)
    (cap : ∀ v ∈ A, degIn G D v ≤ 2)
    (supply : ∀ T : Finset R, 2 * (∑ r ∈ T, d r) ≤ crossing G A (T.biUnion rows) + 1) :
    ∃ B : R → Finset V, (∀ r, (B r).card = d r ∧ B r ⊆ touching G A (rows r)) ∧
      Pairwise fun i j => Disjoint (B i) (B j) := by
  let offer (r) := touching G A (rows r)
  have hall (T : Finset R) : ∑ r ∈ T, d r ≤ (T.biUnion offer).card := by
    have sub : T.biUnion rows ⊆ D :=
      biUnion_subset_iff_forall_subset.mpr (fun r _ => inside r)
    have link : touching G A (T.biUnion rows) ⊆ T.biUnion offer := by
      intro v hv
      obtain ⟨ha,w,hw,e⟩ := mem_touching.mp hv
      obtain ⟨r,hr,k⟩ := mem_biUnion.mp hw
      exact mem_biUnion.mpr ⟨r,hr,mem_touching.mpr ⟨ha,w,k,e⟩⟩
    have := supply T
    have := crossing_touching sub cap
    have := card_le_card link
    omega
  obtain ⟨pick,inj,hit⟩ := duplicate d offer hall
  let B (r : R) := univ.image (fun j : Fin (d r) => pick ⟨r,j⟩)
  refine ⟨B,fun r => ⟨?_,?_⟩,?_⟩
  · have one : Function.Injective (fun j : Fin (d r) => pick ⟨r,j⟩) :=
      fun _ _ e => eq_of_heq (Sigma.mk.inj (inj e)).2
    rw [show B r = _ from rfl,card_image_of_injective _ one,card_univ,Fintype.card_fin]
  · exact image_subset_iff.mpr (fun j _ => hit ⟨r,j⟩)
  · intro i j ne
    apply Finset.disjoint_left.mpr
    intro v vi vj
    obtain ⟨a,_,eq⟩ := mem_image.mp vi
    obtain ⟨b,_,eq'⟩ := mem_image.mp vj
    exact ne (congrArg Sigma.fst (inj (eq.trans eq'.symm)))

theorem reserve_one (d : R → ℕ) (inside : ∀ r, rows r ⊆ D)
    (dis : Pairwise fun i j => Disjoint (rows i) (rows j))
    (cap : ∀ v ∈ A, degIn G D v ≤ 2)
    (supply : ∀ r, 2 * d r ≤ crossing G A (rows r))
    (hy : y ∈ A) (one : degIn G D y ≤ 1) :
    ∃ B : R → Finset V, (∀ r, (B r).card = d r ∧ B r ⊆ touching G A (rows r) ∧ y ∉ B r) ∧
      Pairwise fun i j => Disjoint (B i) (B j) := by
  have cap' (z) (hz : z ∈ A.erase y) : degIn G D z ≤ 2 := cap _ (mem_erase.mp hz).2
  have short (T : Finset R) : 2 * (∑ r ∈ T, d r) ≤ crossing G (A.erase y) (T.biUnion rows) + 1 := by
    have pair : Set.PairwiseDisjoint (↑T : Set R) rows := fun _ _ _ _ ne => dis ne
    have sub : T.biUnion rows ⊆ D :=
      biUnion_subset_iff_forall_subset.mpr (fun r _ => inside r)
    have le : 2 * (∑ r ∈ T, d r) ≤ crossing G A (T.biUnion rows) := by
      rw [mul_sum,crossing,sum_biUnion pair]
      exact sum_le_sum (fun r _ => supply r)
    rw [crossing_comm] at le ⊢
    have eq := add_sum_erase A (degIn G (T.biUnion rows)) hy
    have := (degIn_mono (G := G) sub y).trans one
    unfold crossing at *
    omega
  obtain ⟨B,h,db⟩ := select_short d inside cap' short
  refine ⟨B,fun r => ⟨(h r).1,?_,?_⟩,db⟩
  · exact (h r).2.trans (filter_subset_filter _ (erase_subset ..))
  exact fun k => notMem_erase _ _ (mem_touching.mp ((h r).2 k)).1

omit [Finite R] [DecidableEq V] [DecidableEq R] in
theorem private_endpoint {B : R → Finset V} {f : V → R ⊕ V}
    (hit : ∀ i, ∀ v ∈ B i, f v = .inl i)
    (free : ∀ v, (∀ i, v ∉ B i) → f v = .inr v) (miss : ∀ i, y ∉ B i) :
    ∀ v ∈ A, f v = f y → v = y := by
  intro v _ eq
  rw [free _ miss] at eq
  by_cases no : ∀ i, v ∉ B i
  · rw [free _ no] at eq
    exact Sum.inr.inj eq
  push Not at no
  obtain ⟨i,hi⟩ := no
  rw [hit i v hi] at eq
  contradiction

theorem equal_triples [Finite V] [Finite L] [DecidableEq L] (left : V → L)
    (four : ∀ l, edgeDegree A left l ≤ 4)
    (inside : ∀ r, rows r ⊆ D) (dis : Pairwise fun i j => Disjoint (rows i) (rows j))
    (cap : ∀ v ∈ A, degIn G D v ≤ 2) (supply : ∀ r, 6 ≤ crossing G A (rows r))
    (hx : x ∈ A) (hy : y ∈ A) (apart : left x ≠ left y) (one : degIn G D y ≤ 1) :
    ∃ c : V → ℕ, (∀ u ∈ A, c u < 4) ∧
      (∀ u ∈ A, ∀ v ∈ A, left u = left v → c u = c v → u = v) ∧
      c x = c y ∧ ∀ r, 3 ≤ ((touching G A (rows r)).image c).card := by
  obtain ⟨B,hb,db⟩ := reserve_one (fun _ => 3) inside dis cap supply hy one
  obtain ⟨f,three,hit,free⟩ := private_leaves A B (fun r => (hb r).1.le) db
  obtain ⟨c,hc,cx,cy⟩ := one_private hx hy apart
    (private_endpoint hit free (fun r => (hb r).2.2)) four three
  refine ⟨c,hc.bound,fun u hu v hv k eq => hc.unique u hu v hv eq (.inl k),cx.trans cy.symm,?_⟩
  intro r
  have sub := (hb r).2.1
  have incl : B r ⊆ A := sub.trans (filter_subset ..)
  have inj : Set.InjOn c ↑(B r) := fun u hu v hv eq =>
    hc.unique _ (incl hu) _ (incl hv) eq (.inr ((hit _ _ hu).trans (hit _ _ hv).symm))
  have := card_le_card (image_subset_image (f := c) sub)
  rwa [card_image_of_injOn inj,(hb r).1] at this

end BK9.V3.Static
