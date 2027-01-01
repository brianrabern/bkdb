import DisagreementCut

/-! # Every additional return costs at least the size of its row -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.V3.Partition Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t : Sides V} {b : Bool} {K : Holds V}
    {C D A B Q R W T : Finset V} {v w x y z i : V}
    {J : SimpleGraph V} [DecidableRel J.Adj]

variable {n : ℕ} {L : V → Finset V}
    (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) s)
    (few : exits G s b W W ≤ 2)

include m sel sink few

theorem disagreement_growth {E : Finset V} (sub : Q ⊆ E)
    (h : ∀ i ∈ Q, P.Returns G r K s b W L i n) :
    Q.Nonempty → n * Q.card + 2 ≤ (settled G s b (· ∈ W) (s b \ W) L E Q).card + n := by
  induction Q using Finset.induction_on with
  | empty => simp
  | @insert i Q fresh ih =>
    have early := (insert_subset_iff.mp sub).2
    have prev := fun j (k : j ∈ Q) => h j (mem_insert_of_mem k)
    have step := (h i (mem_insert_self ..)).progress m sel sink few prev early fresh
    intro _
    rw [card_insert_of_notMem fresh,mul_add,mul_one]
    split at step
    · subst Q; rw [card_empty,mul_zero]; omega
    next ne =>
      have bound := ih early prev (ne_empty_iff_nonempty.mp ne)
      omega

/-- After excluding any one spare, the other returns must supply
at least n times their number of distinct exterior sources. -/
theorem row_splits (h : ∀ j ∈ Q, P.Returns G r K s b W L j n) (last : i ∈ Q) :
    n * (Q.card - 1) ≤ ((Q.erase i).biUnion (splitSources G s b W L Q)).card := by
  have prev := fun j (k : j ∈ Q.erase i) => h j (mem_of_mem_erase k)
  have lower := disagreement_growth m sel sink few Subset.rfl prev
  have step := (h i last).progress m sel sink few prev Subset.rfl (notMem_erase i Q)
  rw [insert_erase last] at step
  have upper := (card_le_card (settled_split (G := G) (s := s) (b := b) (W := W)
    (Q := Q) L i)).trans (card_union_le ..)
  have size : ((exitSet G s b W).image Prod.fst).card ≤ 2 :=
    card_image_le.trans (by rw [exitSet,card_cutEdges]; exact few)
  rw [← card_erase_of_mem last]
  split at step
  · next e => rw [e,card_empty]; simp
  next ne =>
    have low := lower (ne_empty_iff_nonempty.mp ne)
    omega

theorem minimum_splits_of_size (least : P.LeastSupports G r K s b) (bad : MinimalBad G W)
    (off : ∀ j ∈ Q, ∃ o : P.Offer G r K s b j W, n ≤ o.row.card) :
    ∃ R : V → Finset V, (∀ j ∈ Q, MinimalBad G (R j) ∧ j ∈ R j) ∧
      ∀ i ∈ Q, n * (Q.card - 1) ≤
        ((Q.erase i).biUnion (splitSources G s b W R Q)).card := by
  classical
  have pick (j) (k : j ∈ Q) :
      ∃ (T : Finset V) (o : P.Offer G r K s b j W) (J : SimpleGraph V)
        (_ : DecidableRel J.Adj), Witness G (o.afterSwap j b) J T ∧ MinimalBad G T ∧ j ∈ T ∧ n ≤ o.row.card := by
    obtain ⟨o,size⟩ := off j k
    obtain ⟨F,d,T,f,h,t,_⟩ := o.immediate m sel least bad
    exact ⟨T,o,F,d,f,h,t,size⟩
  choose! R p using pick
  refine ⟨R,?_,?_⟩
  · intro j k
    obtain ⟨_,_,_,_,u⟩ := p j k
    exact ⟨u.1,u.2.1⟩
  intro i l
  apply row_splits m sel sink few _ l
  intro j k
  obtain ⟨o,F,d,f,_,t⟩ := p j k
  exact ⟨o,F,d,f,t⟩

theorem Offer.pool_splits (o : P.Offer G r K s b i W)
    (least : P.LeastSupports G r K s b) (bad : MinimalBad G W) :
    ∃ R : V → Finset V, (∀ j ∈ o.pool, MinimalBad G (R j) ∧ j ∈ R j) ∧
      ∀ j ∈ o.pool, o.row.card * (o.pool.card - 1) ≤
        ((o.pool.erase j).biUnion (splitSources G s b W R o.pool)).card :=
  minimum_splits_of_size m sel sink few least bad fun _ k => ⟨{o with spare := k},le_rfl⟩

#print axioms row_splits
#print axioms minimum_splits_of_size
end ThreeEdges.Support.Policy
