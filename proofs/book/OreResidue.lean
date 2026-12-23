import NineReturn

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

open LowTriangle

theorem twin_of_blocked (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (cur : (P.chosen G r).current K s) (rx : Release G (s b) x) (ra : Release G (s b) a)
    (e : G.Adj x a) (no : P.Movable G s b x → P.Movable G s b a → False) :
    P.TwinEnd G s b x a ∨ P.TwinEnd G s b a x := by
  have bad {u v} (hu : Release G (s b) u) (hv : Release G (s b) v) (uv : G.Adj u v)
      (off : ¬ P.Movable G s b u) : P.TwinEnd G s b u v := by
    obtain ⟨_,f,only,w,wq,tw,_⟩ := sel.twin m cur hu hv uv
      (fun e => off (.inr e)) (fun e => off (.inl e))
    exact ⟨off,only,f,w,wq,tw⟩
  by_cases mx : P.Movable G s b x
  · exact .inr (bad ra rx e.symm (no mx))
  exact .inl (bad rx ra e mx)

theorem nine_blocked (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (cur : (P.chosen G r).current K s) (sink : Sink (P.Move G r K b) s)
    (j : Witness G (s b) J W) (nine : W.card = 9) (d : LowTriangle J W T x y)
    (ha : a ∈ slack G (s b) J W) (xa : J.Adj x a) :
    slack G (s b) J W = {a} ∧ (P.TwinEnd G s b x a ∨ P.TwinEnd G s b a x) := by
  classical
  have cap := capJ m cur j
  have ar := (eligible_low m cur j sel ha).outside d j.critical cap
  have ra := (mem_filter.mp ha).2
  have rx := release_high m cur j (d.tip_high j.critical cap).1
  have twin := twin_of_blocked m sel cur rx ra (j.edges xa) (by
    intro mx ma
    obtain ⟨term⟩ := terminal_nine m sel cur j sink nine d ar ra xa mx ma
    exact term.impossible)
  refine ⟨Subset.antisymm ?_ (singleton_subset_iff.mpr ha),twin⟩
  intro v hv
  have vr := (eligible_low m cur j sel hv).outside d j.critical cap
  have rv := (mem_filter.mp hv).2
  apply mem_singleton.mpr
  rcases twin with bad | bad
  · exact bad.2.1 _ rv (j.edges (same_row m sel cur j nine d ar ra xa vr rv))
  by_contra ne
  have av := nine_clique d j.critical nine _ ar _ vr (Ne.symm ne)
  have vx := bad.2.1 _ rv (j.edges av)
  exact (mem_sdiff.mp vr).2 (vx.symm ▸ mem_insert_self ..)

def OreResidue (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Sides V) (b : Bool) (J : SimpleGraph V) [DecidableRel J.Adj] (W : Finset V) :=
  (W.card = 9 ∧ ∃ T x y, LowTriangle J W T x y ∧
    (slack G (s b) J W = ∅ ∨ ∃ a, J.Adj x a ∧ slack G (s b) J W = {a} ∧
      (P.TwinEnd G s b x a ∨ P.TwinEnd G s b a x))) ∨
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
  · obtain ⟨T,x,y,d,_,_⟩ := tip
    refine .inl ⟨nine,?_⟩
    rcases (slack G (s b) J W).eq_empty_or_nonempty with eq | ⟨a,ha⟩
    · exact ⟨_,_,_,d,.inl eq⟩
    have ar := (eligible_low m cur j sel ha).outside d j.critical cap
    rcases nine_rows j.critical nine d ar with xa | ya
    · exact ⟨_,_,_,d,.inr ⟨a,xa,nine_blocked m sel cur sink j nine d ha xa⟩⟩
    exact ⟨_,_,_,d.swap,.inr ⟨a,ya,nine_blocked m sel cur sink j nine d.swap ha ya⟩⟩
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
  have hx := (d.tip_high j.critical cap).1
  apply twin_of_blocked m sel cur (release_high m cur j hx) (release_high m cur j ha) (j.edges xa)
  intro mx ma
  obtain ⟨term⟩ := terminal_large m sel cur j sink ore big d ha xa mx ma
  exact term.impossible

theorem OreResidue.one (res : P.OreResidue G s b J W) :
    (slack G (s b) J W).card ≤ 1 := by
  rcases res with ⟨_,_,_,_,_,eq | ⟨a,_,eq,_⟩⟩ | h
  · simp [eq]
  · simp [eq]
  exact h.2.1

theorem ore_induced (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (cur : (P.chosen G r).current K s) (sink : Sink (P.Move G r K b) s)
    (j : Witness G (s b) J W) (ore : FiveOreOn J W)
    (vw : v ∈ W) (uw : u ∈ W) : G.Adj v u ↔ J.Adj v u :=
  ⟨induced_of_slack m cur j (ore_residue m sel cur sink j ore).one vw uw,fun e => j.edges e⟩

#print axioms ore_residue
#print axioms ore_induced
end ThreeEdges.Support.Policy
