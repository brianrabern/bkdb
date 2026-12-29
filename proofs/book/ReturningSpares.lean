import ReplaySquare

/-! # At most one spare can avoid four exits on all its first returns -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition Relation TwoExits
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t p : Sides V} {b : Bool}
    {x w q : V} {J F I : SimpleGraph V} [DecidableRel J.Adj]
    [DecidableRel F.Adj] [DecidableRel I.Adj]
    {W T B Y S A C : Finset V} {K : Holds V}

/-- The departure itself must be legal. After that, only moves avoiding
the old remainder are used up to the indicated contact. -/
def ReturnsFour (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : Sides V) (K : Holds V) (s : Sides V) (b : Bool) (x w : V) (W : Finset V) : Prop :=
  P.Move G r K b s (exchange s b x w) ∧
    ∃ t, ReflTransGen (P.MoveAvoiding G r K b (W.erase x)) (exchange s b x w) t ∧
      ∃ F T, Witness G (t b) F T ∧ (W.erase x ∩ T).Nonempty ∧
        ∃ H U, Witness G (t b) H U ∧ U ⊆ T ∧ 4 ≤ exits G t b U U

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) s) (o : P.Offer G r K s b w W)
include m sel sink o

/-- No bound at the starting witness and no choice of priority
between the two spares. -/
theorem Offer.either_return {i} (hi : i ∈ o.pool) (hq : q ∈ o.pool) (diff : i ≠ q) :
    P.ReturnsFour G r K s b o.high i W ∨ P.ReturnsFour G r K s b o.high q W := by
  classical
  let a : P.Offer G r K s b i W := {o with spare := hi}
  let c : P.Offer G r K s b q W := {o with spare := hq}
  obtain ⟨d,next⟩ := a.move_data m sel
  obtain ⟨e,after⟩ := c.move_data m sel
  obtain ⟨t,path,_,cur,F,T,f,hit⟩ := d.first_contact m sel sink next .refl
  have pre := a.replay m sel sink d next e after diff path
  rcases o.ready.four_on_return m sel sink d next path cur f e after hit a c diff
    o.hrow o.size hi hq with big | ⟨p,steps,Y⟩
  · exact .inl ⟨⟨o.graph,_,W,o.high,i,d,rfl,next⟩,t,path,F,T,f,hit,big⟩
  · exact .inr ⟨⟨o.graph,_,W,o.high,q,e,rfl,after⟩,p,pre.trans steps,Y⟩

theorem Offer.all_but_one :
    ∃ i ∈ o.pool, ∀ q ∈ o.pool, i ≠ q → P.ReturnsFour G r K s b o.high q W := by
  classical
  by_cases all : ∀ i ∈ o.pool, P.ReturnsFour G r K s b o.high i W
  · exact ⟨w,o.spare,fun q h _ => all q h⟩
  push Not at all
  obtain ⟨i,hi,no⟩ := all
  exact ⟨i,hi,fun _ h ne => (o.either_return m sel sink hi h ne).resolve_left no⟩

#print axioms Offer.all_but_one
end ThreeEdges.Support.Policy
