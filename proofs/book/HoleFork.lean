import HoleReset
import TwoNeutral

/-! # Two choices for opening the same holes -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition Relation
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t u : Sides V} {b : Bool}
    {K : Holds V} {D C A B : Finset V} {p : V → V} {z : V}

variable {W : Finset V} {q w : V}
namespace Offer
variable (o : P.Offer G r K s b q W)

def sibling (i : V) (hi : i ∈ o.pool) : P.Offer G r K s b i W :=
  {o with spare := hi}

def afterSwap (o : P.Offer G r K s b q W) (i : V) := exchange s b o.high i

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) s)
include m sel o

theorem choose_spare (hi : w ∈ o.pool) :
    P.Move G r K b s (o.afterSwap w) := by
  obtain ⟨d,next⟩ := (o.sibling w hi).move_data m sel
  exact ⟨o.graph,o.dec,W,o.high,w,d,rfl,next⟩

include sink
/-- Two fixed contacts of the original support become holes
whichever replacement is chosen. -/
theorem common_losses :
    ∃ u ∈ W ∩ fixed G s b, ∃ v ∈ W ∩ fixed G s b, u ≠ v ∧
      ∀ i ∈ o.pool, u ∈ P.holes G r K (o.afterSwap i) b ∧
        v ∈ P.holes G r K (o.afterSwap i) b := by
  classical
  obtain ⟨u,uf,v,vf,ne,hu,hv,ud,vd,us,vs⟩ :=
    o.ready.qualifies m sel o.j o.first o.hrow ((show 1 < 3 by decide).trans_le o.size)
  have d := (o.move_data m sel).1
  have uw := (d.all_contacts m (mem_filter.mp uf).1 hu).1
  have vw := (d.all_contacts m (mem_filter.mp vf).1 hv).1
  refine ⟨u,mem_inter.mpr ⟨uw,uf⟩,v,mem_inter.mpr ⟨vw,vf⟩,ne,?_⟩
  intro i hi
  have step := ReflTransGen.single (o.choose_spare m sel hi)
  have lose (z) (zf : z ∈ fixed G s b) (hz : G.Adj o.high z) (no : ¬ G.Adj i z) :
      z ∈ P.holes G r K (o.afterSwap i) b := by
    refine mem_hole_iff.mpr ⟨(fixed_eq m sel sink step).ge zf,s,sink _ step,?_⟩
    have e := ((o.sibling i hi).move_data m sel).1.step_degree m z
    change degIn G (o.afterSwap i b) z + (if G.Adj z o.high then 1 else 0) = _ at e
    rw [ite_eq_left hz.symm,ite_eq_right (show ¬ G.Adj z i from fun a => no a.symm)] at e
    omega
  exact ⟨lose u uf hu (fun e => o.ready.excludes m sel hi ud e us o.j uw),
    lose v vf hv (fun e => o.ready.excludes m sel hi vd e vs o.j vw)⟩

/-- A hole filled by one choice survives *all* the other choices. -/
theorem one_filler {i j : V} (hi : i ∈ o.pool) (hj : j ∈ o.pool)
    (h : z ∈ P.holes G r K s b)
    (a : z ∉ P.holes G r K (o.afterSwap i) b)
    (c : z ∉ P.holes G r K (o.afterSwap j) b) : i = j := by
  classical
  have zf := (mem_hole_iff.mp h).1
  have out : z ∉ W := fun zw => by
    obtain ⟨_,_,p,more⟩ := mem_hole_iff.mp h
    exact more.not_ge (seen_top m sel sink p zf ⟨o.graph,W,o.j,zw⟩)
  have sees (v : V) (hv : v ∈ o.pool) (no : z ∉ P.holes G r K (o.afterSwap v) b) :
      G.Adj v z := by
    by_contra miss
    have k := degree_plus_hole m sel sink (.single (o.choose_spare m sel hv)) zf
    rw [ite_eq_left h,ite_eq_right no] at k
    have e := ((o.sibling v hv).move_data m sel).1.step_degree m z
    change degIn G (o.afterSwap v b) z + (if G.Adj z o.high then 1 else 0) = _ at e
    rw [ite_eq_right (show ¬ G.Adj z v from fun u => miss u.symm)] at e
    omega
  have one : ConnOn G {z} := by
    intro l hl k hk
    rw [mem_singleton.mp hl,mem_singleton.mp hk]
  exact (o.sibling i hi).private_component m sel sink (o.sibling j hj)
    (singleton_subset_iff.mpr zf) one (mem_singleton_self _) out (sees _ hi a)
    (mem_singleton_self _) out (sees _ hj c)

#print axioms common_losses
#print axioms one_filler
end Offer
end ThreeEdges.Support.Policy
