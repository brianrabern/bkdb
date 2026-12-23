import FamilyPairs

/-! # The display system for a full family is fixed before minimisation -/

namespace BK9.V3.Slots.MovingFamily
open Finset SimpleGraph HighLabels BK9.V3.Partition
variable {A N V : Type*} [DecidableEq V] [Fintype V]
    {F : Restriction A N V} {G J K : SimpleGraph V}
    [DecidableRel G.Adj] {s : A} {S R : Finset V} {P : Finset (Finset V)}
    {t : V → Finset V} {m : V → V} (M : MovingFamily G F) (uniq : M.PartnerUnique)

def displays : Displays G F where
  pair := M.pair
  symm _ _ _ := M.reverse
  apart _ _ _ := M.apart
  unique := uniq
  clique := M.nodes.clique
  saturated _ _ := M.saturated
  current_four s n x h _ := M.nodes.four s n x h
  tip _ _ mem _ _ := M.tip mem
  plain := M.plain
  plain_rows _ _ _ := M.plain_valid
  strength := M.strong

variable [DecidableRel J.Adj] (occ : M.occurs s J S P)
include occ

theorem placement : (M.displays uniq).WitnessPlacement s J S P := by
  have q := M.positions occ
  have i := M.inputs occ
  refine ⟨q.inside,q.fixed,q.moving,?_,q.same,q.touch,?_,q.lone,i.protected_low,i.cap⟩
  · intro T x y d
    exact ⟨J,_,S,P,T,occ,d⟩
  · intro x n hx xn _
    obtain ⟨_,h⟩ := q.moving hx
    exact M.nodes.four s n x ⟨h.1,xn⟩

theorem recorded [DecidableRel K.Adj] (p : ProtectedReduction J S P t m K R) :
    (M.displays uniq).Recorded J S P m K R := by
  constructor
  · intro T h j x n d eq e hn
    exact ⟨s,J,_,S,P,t,m,K,_,R,T,x,j,occ,p,d,eq,e,hn⟩
  · intro T h j x d xt e
    have mark := (mem_inter.mp xt).2
    exact ⟨s,J,_,S,P,t x,x,j,occ,p.family.terminal x mark,mark,p.off (p.tips d).2,e⟩

end BK9.V3.Slots.MovingFamily
