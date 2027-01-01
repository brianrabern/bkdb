import ReplaySquare
import CommonFive
import DisagreementExits

/-! # At most one spare can introduce any minimal obstruction with fewer than four exits -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.V3.Partition Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t : Sides V} {b : Bool} {K : Holds V}
    {C D A B Q R W T : Finset V} {v w x y z i : V}
    {J : SimpleGraph V} [DecidableRel J.Adj]

noncomputable def smallSupports (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Sides V) (b : Bool) :=
  (minimalSupports G (s b)).filter fun W => exits G s b W W ≤ 3

omit [Fintype V] in
theorem mem_small : T ∈ smallSupports G s b ↔ T ⊆ s b ∧ MinimalBad G T ∧ exits G s b T T ≤ 3 := by
  simp [smallSupports,minimalSupports,and_assoc]

def Introduces (G : SimpleGraph V) [DecidableRel G.Adj] (s : Sides V) (b : Bool) (x i : V) :=
  ∃ T ∈ smallSupports G (exchange s b x i) b, i ∈ T

omit [Fintype V] [DecidableRel J.Adj] in
private theorem no_inside (k : T ∈ smallSupports G s b) (f : Witness G (s b) J W)
    (sub : W ⊆ T) (many : 4 ≤ exits G s b W W) : False := by
  obtain ⟨_,bad,lo⟩ := mem_small.mp k
  by_cases eq : W = T
  · subst W; omega
  exact f.critical.bad (colOn_of_subgraph (bad.2 _ (ssubset_of_subset_of_ne sub eq)) Subset.rfl
    (fun _ _ _ _ e => f.edges e))

variable (o : P.Offer G r K s b i W)
    (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) s)
include o m sel sink

omit [DecidableRel J.Adj] in
theorem Offer.meets_old (f : Witness G (o.afterSwap i b) J T) (it : i ∈ T) :
    (W.erase o.high ∩ T).Nonempty := by
  obtain ⟨v,k,l⟩ := (o.both m sel sink f it).1
  have p := f.sub (mem_of_mem_erase k)
  simp only [afterSwap,exchange,↓reduceIte] at p
  have here := (mem_insert.mp p).resolve_left (mem_erase.mp k).1
  exact ⟨v,mem_inter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp here).1,l⟩,mem_of_mem_erase k⟩⟩

/-- Neither the old support nor the number of its exits is restricted. -/
theorem Offer.unique_introduction {j : V} (k : j ∈ o.pool)
    (a : Introduces G s b o.high i) (c : Introduces G s b o.high j) : i = j := by
  by_contra diff
  let q := o.sibling j k
  obtain ⟨T,u,it⟩ := a
  obtain ⟨Y,v,jy⟩ := c
  obtain ⟨F,_,f⟩ := (mem_small.mp u).2.1.realise (mem_small.mp u).1
  obtain ⟨I,_,g⟩ := (mem_small.mp v).2.1.realise (mem_small.mp v).1
  obtain ⟨d,next⟩ := o.move_data m sel
  obtain ⟨e,after⟩ := q.move_data m sel
  have steps : ReflTransGen (P.MoveAvoiding G r K b (W.erase o.high))
      (exchange (exchange s b o.high i) b i j) (exchange s b o.high j) := by
    have eq : exchange (exchange s b o.high i) b i j = exchange s b o.high j := by
      have ws := o.away
      have away := o.ready.away o.spare
      have xw := (mem_anchors.mp d.hit).2.ne
      have xq : o.high ≠ j := (mem_anchors.mp e.hit).2.ne
      funext l
      ext z
      by_cases h : l = b <;> simp [exchange,h] <;> grind
    rw [eq]
  rcases o.ready.replay_square m sel sink d next .refl next f e after .refl after g
    (o.meets_old m sel sink f it) (q.meets_old m sel sink g jy) o q diff steps
    o.hrow o.size o.spare k with ⟨_,_,h,sub,hi⟩|⟨_,_,h,sub,hi⟩
  · exact no_inside u h sub hi
  exact no_inside v h sub hi

theorem Offer.avoids_small :
    ∃ j ∈ o.pool, ¬ Introduces G s b o.high j := by
  by_cases h : Introduces G s b o.high i
  · have size := o.ready.size
    have many := o.size
    obtain ⟨j,k⟩ := card_pos.mp (show 0 < (o.pool.erase i).card by
      rw [card_erase_of_mem o.spare]; omega)
    obtain ⟨ne,u⟩ := mem_erase.mp k
    exact ⟨j,u,fun p => ne (o.unique_introduction m sel sink u h p).symm⟩
  exact ⟨i,o.spare,h⟩

#print axioms Offer.unique_introduction
end ThreeEdges.Support.Policy
