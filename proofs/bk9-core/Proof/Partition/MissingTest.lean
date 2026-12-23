import Partition.DoubleTest

/-! # A353 v2 VIII §3. Every remaining missing contact qualifies for declaration -/

namespace BK9.V3.Partition
open Finset Relation

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {p : Position V} {D I : Finset V}
  {l k : Lift V} {x v : V}

theorem Stage.ordinary_test (g : Stage G p D l) (m : Reverse.Minimum G)
    (path : ReflTransGen (Transit G p D) l k) (use : Histories.OrdinaryUse G D k I x)
    (unc : ¬ CountedFour G l.state.B (l.rows I))
    (vh : v ∈ l.state.H) (off : Off l.state.right v) (no : ¬ Completes G (l.rows I) v)
    (hit : x ∈ l.rows I) (e : G.Adj v x) :
    Histories.Test G p D l I v ∧ (actualRows G p D l I).card ≤ 5 := by
  have t := g.reached m path
  have opt := ((use.depart m t).option m t.tied.toBest).before (transit_restricted m path)
  refine ⟨Partition.ordinary_test m g path use unc vh off no ⟨x,hit,opt,e⟩,?_⟩
  rw [(ordinary_support m g path use unc).2]
  exact (card_insert_le _ _).trans (by rw [((use.site m t path).index m g |>.walk m path).1.four.card_eq])

theorem Stage.missing_test (g : Stage G p D l) (m : Reverse.Minimum G)
    (path : ReflTransGen (Transit G p D) l k) (old : x ∈ l.state.H)
    (c : Changing G p D k I) (row : x ∈ k.rows I) (unc : ¬ CountedFour G k.state.B (k.rows I))
    (vh : v ∈ k.state.H) (small : ¬ Large G v) (off : Off k.state.right v)
    (none : ¬ ∃ Q ⊆ k.state.B, G.IsNClique 4 Q ∧ Completes G Q v)
    (edge : G.Adj v x) :
    Histories.Test G p D k I v ∧ (actualRows G p D k I).card ≤ 5 := by
  obtain ⟨n,walk,y,r,a,eq⟩ := g.missing_use m path old c row
  have t := g.reached m path
  have f := c.index m t
  have no : ¬ Completes G (k.rows I) v := fun h => none ⟨_,f.sub,f.four,h⟩
  have unc' : ¬ CountedFour G n.state.B (anchors G n.state.B x) := by
    rw [← eq]
    exact fun h => unc (h.walk m (t.terminal _ walk))
  have sx : ¬ Large G x := by
    intro big
    have e := (a.wide m).effect m
    exact unc' ⟨_,(a.source.stable m).primary.flip.large_isolated m e.own big e.saves,Subset.refl _⟩
  obtain ⟨J,W,w,hx,dec,rule⟩ := a.test
  have high (hi : 5 ≤ degIn J W x) : High G (n.state.H \ D) x := ⟨J,W,w,hx,dec,hi⟩
  cases rule with
  | high hi free =>
    exact t.ordinary_test m walk ⟨eq,high hi,sx,free⟩ unc vh off no row edge
  | omitted cl xx => exact (sx (cl.large xx)).elim
  | single hi lab xr only one select =>
    exact (t.no_selective m c unc vh small off none walk eq edge lab select).elim
  | @double i z u R hi lab xr pair =>
    exact t.double_test m walk ⟨eq,high hi,i,R,z,lab,xr,pair⟩ unc vh off row edge
  | additional _ _ place =>
    rcases place with ⟨X,cl,_,xx⟩|⟨_,_,count,_⟩
    · exact (sx (cl.large xx)).elim
    exact (unc' count).elim

end BK9.V3.Partition
