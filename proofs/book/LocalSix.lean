import ImmediateReturn

/-! # The common five-exit exception disappears at a minimum -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition Relation
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t u : Sides V} {b : Bool}
    {K : Holds V} {D C A B : Finset V} {p : V → V} {z : V}

variable {W T : Finset V} {w q : V} {F : SimpleGraph V} [DecidableRel F.Adj]

omit [Fintype V] in
theorem MinimalBad.thin (h : MinimalBad G T) (wt : w ∈ T) (no : ¬ ProperFour F T)
    (few : exits G t b T T ≤ 5) : ThinReturn G t b F T w := by
  refine ⟨no,few,?_⟩
  intro H U j sub out
  have small : U ⊂ T := ⟨sub,fun k => out (k wt)⟩
  exact (j.critical.bad (colOn_of_subgraph (h.2 _ small) Subset.rfl
    (fun _ _ _ _ e => j.edges e))).elim

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) s)
    (o : P.Offer G r K s b w W)
include m sel sink o

/-- At a minimum, compare just three positions. A proper cut or six
exits already occur on one of the three minimal supports. -/
theorem Offer.local_six (least : P.LeastSupports G r K s b) (bad : MinimalBad G W)
    (hq : q ∈ o.pool) (diff : w ≠ q) :
    ∃ t, (t = s ∨ t = exchange s b o.high w ∨ t = exchange s b o.high q) ∧
      ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj) (U : Finset V),
        Witness G (t b) H U ∧ MinimalBad G U ∧ (ProperFour H U ∨ 6 ≤ exits G t b U U) := by
  classical
  let c : P.Offer G r K s b q W := {o with spare := hq}
  obtain ⟨d,next⟩ := o.move_data m sel
  obtain ⟨e,after⟩ := c.move_data m sel
  obtain ⟨F,dec,T,f,minT,wt,hit⟩ := o.immediate m sel least bad
  obtain ⟨I,dec',Y,j,minY,qy,touch⟩ := c.immediate m sel least bad
  have steps : ReflTransGen (P.MoveAvoiding G r K b (W.erase o.high))
      (exchange (exchange s b o.high w) b w q) (exchange s b o.high q) := by
      have eq : exchange (exchange s b o.high w) b w q = exchange s b o.high q := by
        have ws := o.away
        have away := o.ready.away o.spare
        have xw := (mem_anchors.mp d.hit).2.ne
        have xq := (mem_anchors.mp e.hit).2.ne
        funext i
        ext v
        by_cases h : i = b <;> simp [exchange,h] <;> grind
      rw [eq]
  by_contra no
  have clear : ¬ ProperFour F T := fun k =>
    no ⟨_,.inr (.inl rfl),F,dec,T,f,minT,.inl k⟩
  have clean : ¬ ProperFour I Y := fun k =>
    no ⟨_,.inr (.inr rfl),I,dec',Y,j,minY,.inl k⟩
  have a : exits G (exchange s b o.high w) b T T ≤ 5 := by
    by_contra! hi
    exact no ⟨_,.inr (.inl rfl),F,dec,T,f,minT,.inr hi⟩
  have b' : exits G (exchange s b o.high q) b Y Y ≤ 5 := by
    by_contra! hi
    exact no ⟨_,.inr (.inr rfl),I,dec',Y,j,minY,.inr hi⟩
  have few : exits G s b W W ≤ 5 := by
    by_contra! hi
    exact no ⟨_,.inl rfl,o.graph,o.dec,W,o.j,bad,.inr hi⟩
  have cut := o.ready.five_replay m sel sink d next .refl next f e after .refl after j
    hit touch o c diff steps o.hrow o.size o.spare hq (minT.thin wt clear a)
    (minY.thin qy clean b') (.inl few)
  exact no ⟨_,.inl rfl,o.graph,o.dec,W,o.j,bad,.inl cut⟩

#print axioms Offer.local_six
end ThreeEdges.Support.Policy
