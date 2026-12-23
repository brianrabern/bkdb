import FinalContact

/-! # The final contradiction for the restricted family, XV

No witness orders or assignment conclusions are hypotheses of
MovingFamily.impossible. The outstanding inputs from prior sections are
made explicit through the family and the comparison structures.
-/

namespace BK9.V3.Slots
open Finset SimpleGraph HighLabels BK9.V3.Partition
open scoped Classical
variable {A N V : Type*} [DecidableEq V] [Fintype V] [DecidableEq N] [Fintype N]
    {F : Restriction A N V} {G J K : SimpleGraph V} [DecidableRel G.Adj]
    {s : A} {blocked : N → Finset V} {S R : Finset V} {P : Finset (Finset V)}
    {t : V → Finset V} {m : V → V} (M : MovingFamily G F)

/-- Small-parent and edge inputs of XIV together with their stated
consequences in VIII and XV §1. See SmallTests for the exact claims. -/
structure DisplayInputs (M : MovingFamily G F) : Prop where
  parents : ∀ {s J S P}, M.occurs s J S P → SmallParents S P
  edges : ∀ {s J S P t m K R} [DecidableRel J.Adj] [DecidableRel K.Adj],
    M.occurs s J S P → ProtectedReduction J S P t m K R → DisplayEdges J S P m
  low : ∀ {s J S P} [DecidableRel J.Adj], M.occurs s J S P → NoCandidateLow F J S P

namespace MovingFamily
variable (uniq : M.PartnerUnique) (later : LaterComparisons M)
    (test : LabelTests M) (re : Reentry M)
include later test re

theorem no_solution [DecidableRel J.Adj] [DecidableRel K.Adj]
    (sol : Matching.Solution F.family (M.displays uniq).matching blocked s)
    (occ : M.occurs s J S P) (p : ProtectedReduction J S P t m K R)
    (small : SmallParents S P) (edge : DisplayEdges J S P m) (ban : NoCandidateLow F J S P) :
    False := by
  obtain ⟨_,_,nine,i,x,z,U,eq,_,_,dy,dx,e,d,clear⟩ :=
    M.last_witness uniq sol occ p small edge ban later re
  obtain ⟨a,b,c,f⟩ := p.layout nine eq d clear e
  have q := M.positions occ
  obtain ⟨X,hx⟩ := q.moving f.dx
  obtain ⟨Y,hy⟩ := q.moving dy
  obtain ⟨Z,hz⟩ := q.moving f.dz
  have same := q.same dy (p.sub dx.1) e hy.2 hx.2
  subst Y
  have side : MarkedSide M s J S P U (t i) i (m i) x z a b c X Z :=
    ⟨occ,f,hx,hy,hz⟩
  obtain ⟨l,r,g,pool,ord,_,plain⟩ := side.last_special later test re uniq sol
  exact g.not_plain pool test later uniq ord plain

/-- The full assignment, the common minimum, all reductions and the
order split are constructed within this implication. -/
theorem impossible [Fintype A] (inputs : DisplayInputs M) (unique : M.PartnerUnique) : False := by
  obtain ⟨blocked,s,J,inst,S,P,t,m,K,dK,R,sol,occ,p,_⟩ := M.exists_small unique
  exact M.no_solution unique later test re sol occ p (inputs.parents occ) (inputs.edges occ p)
    (inputs.low occ)

end MovingFamily
end BK9.V3.Slots
