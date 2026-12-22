import StaticAddition
import SeparateMatching
import Requests

/-! # IX §3. Selecting and colouring distinct contact positions -/

namespace BK9.V3.Static
open Finset SimpleGraph Requests
variable {V R L : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A D C : Finset V} {rows : R → Finset V} {v x y : V}

def touching (G : SimpleGraph V) [DecidableRel G.Adj] (A C : Finset V) :=
  A.filter fun v => ∃ w ∈ C, G.Adj v w

omit [DecidableEq V] in
theorem mem_touching : v ∈ touching G A C ↔ v ∈ A ∧ ∃ w ∈ C, G.Adj v w := mem_filter

omit [DecidableEq V] in
theorem crossing_touching (sub : C ⊆ D) (cap : ∀ v ∈ A, degIn G D v ≤ 2) :
    crossing G A C ≤ 2 * (touching G A C).card := by
  rw [crossing_comm]
  have eq : ∑ v ∈ touching G A C, degIn G C v = crossing G C A := by
    apply sum_filter_of_ne
    intro v _ ne
    exact degIn_pos_iff.mp (Nat.pos_of_ne_zero ne)
  rw [← eq,mul_comm]
  exact sum_le_card_nsmul _ _ _ (fun v hv =>
    (degIn_mono sub v).trans (cap v (mem_touching.mp hv).1))

variable [Finite R] [DecidableEq R]

/-- Each region supplies at least twice its demand in incidences, and each
position occurs at most twice overall. Disjoint selections may then be made. -/
theorem select_contacts (d : R → ℕ) (inside : ∀ r, rows r ⊆ D)
    (dis : Pairwise fun i j => Disjoint (rows i) (rows j))
    (cap : ∀ v ∈ A, degIn G D v ≤ 2)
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

omit [Finite R] in
theorem private_leaves (A : Finset V) (B : R → Finset V)
    (size : ∀ r, (B r).card ≤ 3) (dis : Pairwise fun i j => Disjoint (B i) (B j)) :
    ∃ f : V → R ⊕ V, (∀ r, edgeDegree A f r ≤ 3) ∧ (∀ i, ∀ v ∈ B i, f v = .inl i) ∧
      ∀ v, (∀ i, v ∉ B i) → f v = .inr v := by
  classical
  let f (v) : R ⊕ V := if h : ∃ i, v ∈ B i then .inl h.choose else .inr v
  have active (i) (v) (hv : v ∈ B i) : f v = .inl i := by
    have h : ∃ j, v ∈ B j := ⟨i,hv⟩
    have eq : h.choose = i := by
      by_contra no
      exact Finset.disjoint_left.mp (dis no) h.choose_spec hv
    unfold f
    rw [dite_eq_left h,eq]
  refine ⟨f,?_,active,?_⟩
  · rintro (i | v)
    · refine le_trans (card_le_card ?_) (size i)
      intro w hw
      have eq := (mem_filter.mp hw).2
      unfold f at eq
      split at eq
      · rename_i h
        exact (Sum.inl.inj eq) ▸ h.choose_spec
      · contradiction
    · have sub : (A.filter fun w => f w = .inr v) ⊆ {v} := by
        intro w hw
        have eq := (mem_filter.mp hw).2
        unfold f at eq
        split at eq
        · contradiction
        · exact mem_singleton.mpr (Sum.inr.inj eq)
      exact (card_le_card sub).trans (by simp)
  · intro v out
    exact dite_eq_right (fun h => h.elim out)

variable [Finite L] [DecidableEq L]

/-- Assign three distinct colours on the contact positions of every region
while separating two specified positions. -/
theorem colour_triples [Finite V] (left : V → L) (four : ∀ l, edgeDegree A left l ≤ 4)
    (inside : ∀ r, rows r ⊆ D) (dis : Pairwise fun i j => Disjoint (rows i) (rows j))
    (cap : ∀ v ∈ A, degIn G D v ≤ 2) (supply : ∀ r, 6 ≤ crossing G A (rows r))
    (hx : x ∈ A) (hy : y ∈ A) (ne : x ≠ y) :
    ∃ c : V → ℕ, (∀ u ∈ A, c u < 4) ∧
      (∀ u ∈ A, ∀ v ∈ A, left u = left v → u ≠ v → c u ≠ c v) ∧
      c x ≠ c y ∧ ∀ r, 3 ≤ ((touching G A (rows r)).image c).card := by
  obtain ⟨B,hb,db⟩ := select_contacts (fun _ => 3) inside dis cap supply
  obtain ⟨f,three,hit,_⟩ := private_leaves A B (fun r => (hb r).1.le) db
  obtain ⟨c,hc,cx,cy⟩ := separated_colouring hx hy ne four three
  refine ⟨c,hc.bound,fun u hu v hv k uv eq => uv (hc.unique u hu v hv eq (.inl k)),by omega,?_⟩
  intro r
  have sub := (hb r).2
  have incl : B r ⊆ A := sub.trans (filter_subset ..)
  have inj : Set.InjOn c ↑(B r) := fun u hu v hv eq =>
    hc.unique _ (incl hu) _ (incl hv) eq (.inr ((hit _ _ hu).trans (hit _ _ hv).symm))
  have := card_le_card (image_subset_image (f := c) sub)
  rwa [card_image_of_injOn inj,(hb r).1] at this

end BK9.V3.Static
