import SinkBlockCut
import BlockEdge

/-! # If a fixed edge separates incoming neighbours, locate a two-edge cut -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t u : Sides V} {b : Bool} {K : Holds V}
    {D A B Q R Z W F : Finset V} {v w x y z i : V} {c : V → ℕ}

open ThreeEdges.SmallCuts
variable {J : SimpleGraph V} [DecidableRel J.Adj]
    (d : P.Departure G r K s b x w J W) (m : Reverse.Minimum G)
    (next : (P.chosen G r).current K (exchange s b x w)) (sel : P.Selected G r K)
    (two : D.card = 2) (cl : CliqueOn G D)

include d m two cl in
theorem Departure.edge_cut (fix : D ⊆ fixed G s b)
    (bad : ¬ Together G (((s b).erase x) \ D) x 0) :
    LowShore.EdgeCutAt J W D x := by
  have sep : ¬ ConnOn J ((W \ D).erase x) := fun h => bad (d.avoid_block m h)
  have sub : D ⊆ W := by
    by_contra fail
    obtain ⟨u,i,n⟩ := not_subset.mp fail
    obtain ⟨v,h⟩ := card_eq_one.mp (show (D.erase u).card = 1 by
      rw [card_erase_of_mem i,two])
    have j : v ∈ D := mem_of_mem_erase (h.ge (mem_singleton_self v))
    have eq : (W \ D).erase x = (W.erase x).erase v := by
      ext a
      have := Finset.ext_iff.mp h a
      simp only [mem_erase,mem_sdiff,mem_singleton] at *
      grind
    exact sep (eq.symm ▸ d.connected_off_fixed m (fix j))
  obtain ⟨low,clique⟩ := d.fixed_clique m cl fix sub
  have off : x ∉ D := fun k => (mem_filter.mp (fix k)).2 (d.source m)
  exact LowShore.split_edge d.witness.critical low clique two (mem_sdiff.mpr ⟨d.mem,off⟩)
    ((card_le_card (d.witness.anchors_le x)).trans
      (d.witness.upper (d.cur.1.1.1 b).1 (m.degree_le _) d.mem)) sep

include d m next sel two cl in
/-- The same two fixed vertices supply the cut at some reachable departure.
The critical graph and the departing vertex may have changed. -/
theorem Departure.reachable_cut (sink : Sink (P.Move G r K b) s)
    (fix : D ⊆ fixed G s b) (bad : ¬ Together G (((s b).erase x) \ D) w 0) :
    ∃ t, ReflTransGen (P.Move G r K b) s t ∧ D ⊆ fixed G t b ∧
      ∃ (L : SimpleGraph V) (_ : DecidableRel L.Adj) (T : Finset V) (y a : V), P.Departure G r K t b y a L T ∧
        (P.chosen G r).current K (exchange t b y a) ∧ LowShore.EdgeCutAt L T D y := by
  by_contra no
  apply bad
  apply d.together_off m next sel sink (by omega) fix
  intro t path L dec T y a g n old
  by_contra e
  exact no ⟨t,path,old,L,dec,T,y,a,g,n,g.edge_cut m two cl old e⟩

#print axioms Departure.reachable_cut
end ThreeEdges.Support.Policy
