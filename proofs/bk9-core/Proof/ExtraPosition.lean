import MixedLists

/-! # X §5. One position with three incidences, one input and any number of triples -/

namespace BK9.V3.Static
open Finset SimpleGraph Requests
variable {V R L : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A D C : Finset V} {rows : R → Finset V} {x : V}
variable [Finite R] [DecidableEq R]

theorem select_extra (d : R → ℕ) (inside : ∀ r, rows r ⊆ D)
    (dis : Pairwise fun i j => Disjoint (rows i) (rows j))
    (cap : ∀ v ∈ A, degIn G D v ≤ 2 + if v = x then 1 else 0)
    (supply : ∀ r, 2 * d r ≤ crossing G A (rows r)) :
    ∃ B : R → Finset V, (∀ r, (B r).card = d r ∧ B r ⊆ touching G A (rows r)) ∧
      Pairwise fun i j => Disjoint (B i) (B j) := by
  let offer (r) := touching G A (rows r)
  have hall (T : Finset R) : ∑ r ∈ T, d r ≤ (T.biUnion offer).card := by
    have pair : Set.PairwiseDisjoint (↑T : Set R) rows := fun _ _ _ _ ne => dis ne
    have sub : T.biUnion rows ⊆ D :=
      biUnion_subset_iff_forall_subset.mpr (fun r _ => inside r)
    have link : touching G A (T.biUnion rows) ⊆ T.biUnion offer := by
      intro v hv
      obtain ⟨ha,w,hw,e⟩ := mem_touching.mp hv
      obtain ⟨r,hr,k⟩ := mem_biUnion.mp hw
      exact mem_biUnion.mpr ⟨r,hr,mem_touching.mpr ⟨ha,w,k,e⟩⟩
    have lo : 2 * (∑ r ∈ T, d r) ≤ crossing G A (T.biUnion rows) := by
      rw [mul_sum,crossing,sum_biUnion pair]
      exact sum_le_sum (fun r _ => supply r)
    let F := touching G A (T.biUnion rows)
    have eq : ∑ v ∈ F, degIn G (T.biUnion rows) v = crossing G A (T.biUnion rows) := by
      rw [crossing_comm]
      apply sum_filter_of_ne
      intro v _ ne
      exact degIn_pos_iff.mp (Nat.pos_of_ne_zero ne)
    have bound := sum_le_sum (s := F) (fun v hv =>
      (degIn_mono (G := G) sub v).trans (cap v (mem_touching.mp hv).1))
    rw [eq,sum_add_distrib,sum_const,smul_eq_mul,sum_ite_eq'] at bound
    have le : F.card ≤ (T.biUnion offer).card := card_le_card link
    split at bound <;> omega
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

/-- The singleton input is already a private edge, so one_private replaces
the three parallel dummy edges. -/
theorem input_triples [Finite V] [Finite L] [DecidableEq L] (left : V → L)
    (four : ∀ l, edgeDegree A left l ≤ 4)
    (inside : ∀ r, rows r ⊆ D) (dis : Pairwise fun i j => Disjoint (rows i) (rows j))
    (hx : x ∈ A) (cap : ∀ v ∈ A, degIn G D v ≤ 2 + if v = x then 1 else 0)
    (q : R) (supply : ∀ r, (if r = q then 2 else 6) ≤ crossing G A (rows r))
    (apart : ∀ y ∈ touching G A (rows q), left x ≠ left y) :
    ∃ c : V → ℕ, (∀ u ∈ A, c u < 4) ∧
      (∀ u ∈ A, ∀ v ∈ A, left u = left v → c u = c v → u = v) ∧
      (∃ y ∈ touching G A (rows q), c x = c y) ∧
      ∀ r, r ≠ q → 3 ≤ ((touching G A (rows r)).image c).card := by
  let d (r : R) := if r = q then 1 else 3
  have all (r) : 2 * d r ≤ crossing G A (rows r) := by
    have := supply r
    unfold d
    split <;> split at this <;> first | omega | contradiction
  obtain ⟨B,hb,db⟩ := select_extra d inside dis cap all
  have size : (B q).card = 1 := by rw [(hb q).1];simp [d]
  obtain ⟨y,eq⟩ := card_eq_one.mp size
  have yb : y ∈ B q := eq.symm ▸ mem_singleton_self _
  have hy := (hb q).2 yb
  have small (r) : (B r).card ≤ 3 := by rw [(hb r).1];unfold d;split <;> decide
  obtain ⟨f,three,hit,free⟩ := private_leaves A B small db
  have leaf (v) (_ : v ∈ A) (e : f v = f y) : v = y := by
    rw [hit q y yb] at e
    by_cases no : ∀ r, v ∉ B r
    · rw [free _ no] at e
      contradiction
    push Not at no
    obtain ⟨r,hr⟩ := no
    have rq := Sum.inl.inj ((hit r v hr).symm.trans e)
    rw [rq,eq] at hr
    exact mem_singleton.mp hr
  obtain ⟨c,hc,cx,cy⟩ := one_private hx (mem_touching.mp hy).1 (apart y hy) leaf four three
  refine ⟨c,hc.bound,fun u hu v hv k e => hc.unique u hu v hv e (.inl k),
    ⟨y,hy,cx.trans cy.symm⟩,?_⟩
  intro r ne
  have sub := (hb r).2
  have incl : B r ⊆ A := sub.trans (filter_subset ..)
  have inj : Set.InjOn c ↑(B r) := fun u hu v hv e =>
    hc.unique _ (incl hu) _ (incl hv) e (.inr ((hit _ _ hu).trans (hit _ _ hv).symm))
  have := card_le_card (image_subset_image (f := c) sub)
  rwa [card_image_of_injOn inj,(hb r).1,show d r = 3 from ite_eq_right ne] at this

end BK9.V3.Static
