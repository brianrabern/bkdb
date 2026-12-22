import DirectEdges

/-! # XIV §§3–4. The two parent tests. -/
namespace BK9.V3.Direct.Geometry
open Finset Reverse HighLabels
variable {V : Type} [DecidableEq V] [Fintype V] {G J K : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel J.Adj] [DecidableRel K.Adj] {S R : Finset V}
    {P : Finset (Finset V)} {t : V → Finset V} {m : V → V} {i j : V}
    (c : Geometry G J S P t m) (g : Minimum G) (sub : J ≤ G)
    (ore : FiveOreOn J S) (r : ProtectedReduction J S P t m K R)
include c g sub ore r

/-- A high neighbour of a protected tip survives uncontracted. -/
theorem survives_high (hi : i ∈ protectedSet J S P) (hj : HighAt J S j)
    (e : J.Adj i j) : HighAt K R j := by
  apply r.moving_high hj
  · intro Q hq u
    exact c.protected_apart g sub ore r hi (mem_protected.mpr ⟨hj,Q,hq,u⟩) e
  intro v hv eq
  exact c.no_arrow g sub ore r hi hv (show J.Adj i (m v) from eq ▸ e)

/-- The reduced five has no high, so all protected tips are isolated
among the highs of the parent. The lift of an edge between two marks
would therefore violate one of the three two-display tests. -/
theorem five (n : R.card = 5) : P.card ≤ 1 := by
  have no (x) (hx : x ∈ protectedSet J S P) (a) (ha : HighAt J S a) : ¬ J.Adj x a := by
    intro e
    obtain ⟨k,d⟩ := c.survives_high g sub ore r hx ha e
    have := degIn_card (G := K) k
    omega
  rw [r.label_count]
  apply card_le_one.mpr
  intro i hi j hj
  by_contra ne
  obtain ⟨a,b,u,v,e⟩ := (r.lifts.edge _ (r.marks hi) _ (r.marks hj)).mp
    (r.critical.five_clique n _ (r.marks hi) _ (r.marks hj) ne)
  rcases u with rfl|⟨_,rfl⟩ <;> rcases v with rfl|⟨_,rfl⟩
  · exact c.protected_apart g sub ore r hi hj e
  · exact c.no_arrow g sub ore r hi hj e
  · exact c.no_arrow g sub ore r hj hi e.symm
  exact c.isolated g sub ore r hi hj e (no _ hi) (no _ hj)

theorem no_thirteen (n : S.card = 13) (two : P.card = 2) : False := by
  have := r.size_labels
  have := c.five g sub ore r (by omega)
  omega

theorem smallParents : SmallParents S P :=
  ⟨no_nine g sub r (fun i hi => ⟨c.frame i hi,c.placed i hi⟩),c.no_thirteen g sub ore r⟩

theorem tests : SmallParents S P ∧ DisplayEdges J S P m :=
  ⟨c.smallParents g sub ore r,c.displayEdges g sub ore r⟩

end BK9.V3.Direct.Geometry
