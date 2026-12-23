import TerminalTip

/-! # The remaining Ore witnesses at a sink -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {x y w z : V} {R Q D E : Finset V}
open BK9.V3
variable {J : SimpleGraph V} [DecidableRel J.Adj] {W X Y C T : Finset V}
    {K : Holds V} {u v : V}

variable {A B L U : Finset V} {a c : V} {F : SimpleGraph V} [DecidableRel F.Adj]


/-- The bad end of a terminal edge has a true twin across the cut.
The whole release group consists of this one pair. -/
def TwinEnd (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Sides V) (b : Bool) (x a : V) :=
  ¬ P.Movable G s b x ∧ (∀ z, Release G (s b) z → G.Adj x z → z = a) ∧
  G.IsNClique 6 (carrier G (anchors G (s (!b)) x)) ∧
  ∃ w ∈ anchors G (s (!b)) x, Twins G x w

def OreResidue (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Sides V) (b : Bool) (J : SimpleGraph V) [DecidableRel J.Adj] (W : Finset V) :=
  (W.card = 9 ∧ HasTerminal J W) ∨
  (9 < W.card ∧ (slack G (s b) J W).card ≤ 1 ∧
    (∃ T x y a, LowTriangle J W T x y ∧ HighAt J W a ∧ J.Adj x a) ∧
    ∀ T x y a, LowTriangle J W T x y → HighAt J W a → J.Adj x a →
      P.TwinEnd G s b x a ∨ P.TwinEnd G s b a x)

theorem ore_residue (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (cur : (P.chosen G r).current K s) (sink : Sink (P.Move G r K b) s)
    (j : Witness G (s b) J W) (ore : FiveOreOn J W) : P.OreResidue G s b J W := by
  classical
  have cl := clusters m cur j sel
  have cap := capJ m cur j
  have six := j.large (cur.1.1.1 b).1.left
  have tip := (ore.has_terminal cap cl.covered).resolve_left (fun f => by have := f.1; omega)
  by_cases nine : W.card = 9
  · exact .inl ⟨nine,tip⟩
  have big : 9 < W.card := by have := ore.order; omega
  refine .inr ⟨big,ore_slack m cur j sel ore big,?_,?_⟩
  · obtain ⟨T,x,y,d,_,_⟩ := tip
    have h := j.critical
    have l := (d.ore_reduce h ore).low_split (d.critical h) (d.cap h cap)
      (d.cluster_reduce h cap cl).covered
    have sz := d.size_reduction h
    have low := (d.degrees h (cap _ d.hx) (cap _ d.hy)).2.2.2.2.1
    obtain ⟨a,ha,e⟩ := l.low_sees_high (by omega) x (mem_filter.mpr ⟨mem_insert_self ..,low⟩)
    obtain ⟨ar,ah⟩ := (d.reduced_high h cap).mp ha
    rcases ((d.reverse_join h).split _ ar).mp e with edge | edge
    · exact ⟨_,_,_,_,d,ah,edge⟩
    exact ⟨_,_,_,_,d.swap,ah,edge⟩
  intro T x y a d ha xa
  have bad {u v} (hu : HighAt J W u) (hv : HighAt J W v) (uv : J.Adj u v)
      (no : ¬ P.Movable G s b u) : P.TwinEnd G s b u v := by
    obtain ⟨_,f,only,w,wq,tw,_⟩ := sel.twin m cur (release_high m cur j hu)
      (release_high m cur j hv) (j.edges uv) (fun e => no (.inr e)) (fun e => no (.inl e))
    exact ⟨no,only,f,w,wq,tw⟩
  have hx := (d.tip_high j.critical cap).1
  by_cases mx : P.Movable G s b x
  · by_cases ma : P.Movable G s b a
    · obtain ⟨term⟩ := terminal_large m sel cur j sink ore big d ha xa mx ma
      exact term.impossible.elim
    exact .inr (bad ha hx xa.symm ma)
  exact .inl (bad hx ha xa mx)

#print axioms ore_residue
end ThreeEdges.Support.Policy
