import TransportCut

/-! # The union keeps only the larger error -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.V3.Partition Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t : Sides V} {b : Bool} {K : Holds V}
    {C D A B Q R W T : Finset V} {v w x y z i : V}
    {J : SimpleGraph V} [DecidableRel J.Adj]

variable {p : V → V} {F : SimpleGraph V}
    (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) s) (path : ReflTransGen (P.Move G r K b) s t)
    (cur : (P.chosen G r).current K s) (now : (P.chosen G r).current K t)
    (q : Projection G s t b p)

variable (base : Base G (s b) (· ∈ W)) (sub : W ⊆ s b)

variable {n k l : ℕ}

/-- A guard whose splits across other guards cost at least 4-n. -/
structure Cohesive (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : Sides V) (K : Holds V) (t : Sides V) (b : Bool) (A : Finset V) (n : ℕ) : Prop
    extends P.Guard G r K t b A where
  pays : ∀ B, P.Guard G r K t b B → (A ∩ B).Nonempty → ¬ A ⊆ B →
    4 ≤ ((exitSet G t b B).filter fun e => e.2 ∈ A).card + n

include m sel sink path cur q base sub in
theorem Projection.cohesive (linked : LinkedByWitnesses G (s b) W) :
    P.Cohesive G r K t b (shadow (t b) p W) (W ∩ P.holes G r K t b).card :=
  ⟨q.guards m sel sink path cur base,fun _ => q.pays m sel sink path cur base sub linked⟩

theorem Cohesive.union (a : P.Cohesive G r K t b A n) (c : P.Cohesive G r K t b B k)
    (hit : (A ∩ B).Nonempty) :
    P.Cohesive G r K t b (A ∪ B) (max n k) := by
  refine ⟨a.toGuard.union c.toGuard,?_⟩
  intro D g h no
  have split : ((A ∩ D).Nonempty ∧ ¬ A ⊆ D) ∨ ((B ∩ D).Nonempty ∧ ¬ B ⊆ D) := by
    obtain ⟨u,k⟩ := hit
    obtain ⟨v,l⟩ := h
    by_cases x : A ⊆ D
    · exact .inr ⟨⟨u,mem_inter.mpr ⟨(mem_inter.mp k).2,x (mem_inter.mp k).1⟩⟩,
        fun y => no (union_subset x y)⟩
    by_cases y : B ⊆ D
    · exact .inl ⟨⟨u,mem_inter.mpr ⟨(mem_inter.mp k).1,y (mem_inter.mp k).2⟩⟩,x⟩
    obtain ⟨p,r⟩ := mem_inter.mp l
    rcases mem_union.mp p with m|m
    · exact .inl ⟨⟨v,mem_inter.mpr ⟨m,r⟩⟩,x⟩
    exact .inr ⟨⟨v,mem_inter.mpr ⟨m,r⟩⟩,y⟩
  rcases split with ⟨u,v⟩|⟨u,v⟩
  · apply (a.pays D g u v).trans
    exact Nat.add_le_add (card_le_card (monotone_filter_right _ (fun _ _ k =>
      mem_union_left B k))) (le_max_left ..)
  apply (c.pays D g u v).trans
  exact Nat.add_le_add (card_le_card (monotone_filter_right _ (fun _ _ k =>
    mem_union_right A k))) (le_max_right ..)

/-- The first member D can still pay for a cut of the larger union A. -/
theorem Cohesive.attach (d : P.Cohesive G r K t b D n) (c : P.Cohesive G r K t b B k)
    (a : P.Guard G r K t b A) (sub : D ⊆ A)
    (hit : (D ∩ B).Nonempty) (db : ¬ D ⊆ B) (ba : ¬ B ⊆ A) :
    exits G t b (A ∪ B) (A ∪ B) + 8 ≤ exits G t b A A + exits G t b B B + n + k := by
  have rev : (B ∩ A).Nonempty := by
    obtain ⟨v,h⟩ := hit
    exact ⟨v,mem_inter.mpr ⟨(mem_inter.mp h).2,sub (mem_inter.mp h).1⟩⟩
  have l := c.pays A a rev ba
  have r : 4 ≤ ((exitSet G t b B).filter fun e => e.2 ∈ A).card + n :=
    (d.pays B c.toGuard hit db).trans (Nat.add_le_add_right
      (card_le_card (monotone_filter_right _ (fun _ _ v => sub v))) _)
  let E := exitSet G t b A
  let F := exitSet G t b B
  have sub : exitSet G t b (A ∪ B) ⊆ (E.filter fun e => e.2 ∉ B) ∪ (F.filter fun e => e.2 ∉ A) := by
    intro e h
    obtain ⟨v,z,adj⟩ := mem_cutEdges.mp h
    obtain ⟨k,n⟩ := mem_sdiff.mp v
    obtain ⟨t,u⟩ := mem_sdiff.mp z
    have x := fun p : e.2 ∈ A => u (mem_union_left _ p)
    have y := fun p : e.2 ∈ B => u (mem_union_right _ p)
    rcases mem_union.mp k with p|p
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_cutEdges.mpr ⟨mem_sdiff.mpr ⟨p,n⟩,
        mem_sdiff.mpr ⟨t,x⟩,adj⟩,y⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_cutEdges.mpr ⟨mem_sdiff.mpr ⟨p,n⟩,
      mem_sdiff.mpr ⟨t,y⟩,adj⟩,x⟩)
  have inc := (card_le_card sub).trans (card_union_le ..)
  have left := card_filter_add_card_filter_not (s := E) (fun e : V × V => e.2 ∈ B)
  have right := card_filter_add_card_filter_not (s := F) (fun e : V × V => e.2 ∈ A)
  change 4 ≤ (E.filter fun e => e.2 ∈ B).card + k at l
  change 4 ≤ (F.filter fun e => e.2 ∈ A).card + n at r
  simp only [exits,← card_cutEdges]
  change (exitSet G t b (A ∪ B)).card + 8 ≤ E.card + F.card + n + k
  omega

theorem Cohesive.merge (a : P.Cohesive G r K t b A n) (c : P.Cohesive G r K t b B k)
    (hit : (A ∩ B).Nonempty) (ab : ¬ A ⊆ B) (ba : ¬ B ⊆ A) :
    exits G t b (A ∪ B) (A ∪ B) + 8 ≤ exits G t b A A + exits G t b B B + n + k :=
  a.attach c a.toGuard Subset.rfl hit ab ba

theorem Guard.traps (g : P.Guard G r K t b A) (c : P.Cohesive G r K t b C l)
    (hit : (C ∩ A).Nonempty) (few : exits G t b A A + l < 4) : C ⊆ A := by
  by_contra no
  have le := (c.pays A g hit no).trans (Nat.add_le_add_right (card_filter_le ..) l)
  rw [exitSet,card_cutEdges] at le
  exact few.not_ge le

theorem Cohesive.closed_pair (a : P.Cohesive G r K t b A n) (c : P.Cohesive G r K t b B k)
    (hit : (A ∩ B).Nonempty) (ab : ¬ A ⊆ B) (ba : ¬ B ⊆ A)
    (d : P.Cohesive G r K t b C l) (meet : (C ∩ (A ∪ B)).Nonempty)
    (few : exits G t b A A + exits G t b B B + n + k + l ≤ 11) : C ⊆ A ∪ B := by
  have le := a.merge c hit ab ba
  exact (a.toGuard.union c.toGuard).traps d meet (by omega)

#print axioms Cohesive.union
#print axioms Cohesive.closed_pair
end ThreeEdges.Support.Policy
