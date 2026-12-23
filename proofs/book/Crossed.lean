import CrossTriple

/-! # Unconditional local supply and selection for the three-edge proof -/

namespace ThreeEdges
open Finset SimpleGraph BK9 BK9.V3
namespace Support.Policy
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V}

theorem crossed (m : Reverse.Minimum G) (br : P.Best G r)
    (read : ∀ t, P.With G r t → P = required G t) :
    P.Crossed G r (P.splitSix G r) := by
  rintro t ct b x y edge rx ry ⟨R,a,mark,xr⟩
  by_cases other : P (!b) (carrier G (anchors G (t (!b)) x))
  · exact both m br ct.1 (read t ct.1) rx ry edge a xr mark other
  exact omitted m br ct.1 (read t ct.1) rx ry.1 edge other

/-- All choices through the support selection are now made here. -/
structure Selected (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : Sides V) (K : Holds V) : Prop where
  best : P.Best G r
  backed : P.Backed G r
  read : ∀ t, P.With G r t → P = required G t
  rules : (P.system G r (P.splitSix G r)).Local G
  separated : (P.system G r (P.splitSix G r)).Separated G K
  clustered : Clustered (P.system G r (P.splitSix G r)) G K

theorem selection (m : Reverse.Minimum G) :
    ∃ (A : Policy V) (u : Sides V) (K : Holds V), A.Selected G u K := by
  obtain ⟨_,start⟩ := initial m
  obtain ⟨A,u,br,a,read⟩ := seed_exists start
  let S := A.system G u (A.splitSix G u)
  have loc : S.Local G := local_rules m br a (crossed m br read)
  obtain ⟨K,sep⟩ := System.separate loc m.degree_le
  refine ⟨A,u,K,br,a,read,loc,sep,?_⟩
  intro b
  have d := labels (F := S) m br a (fun _ cs => cs.1)
    (fun _ cs _ _ off rx => mobile_of_clear m br a cs.1 rx off) K b
  exact ⟨_,fun _ _ => System.potential_iff loc d sep⟩

end Support.Policy

def ActionsInput : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Reverse.Minimum G → ∀ (P : Support.Policy V) (r : Sides V) (K : Holds V), P.Selected G r K →
      Nonempty (Support.Actions G (P.system G r (P.splitSix G r)) K)

theorem from_actions (act : ActionsInput) (k : ℕ) (hk : 9 ≤ k) : Bridge.BKat k := by
  apply borodin_kostochka _ k hk
  intro V ft eq G adj m
  obtain ⟨P,r,K,h⟩ := Support.Policy.selection m
  obtain ⟨a⟩ := act V G m P r K h
  exact a.family h.rules m.degree_le

#print axioms Support.Policy.crossed
#print axioms Support.Policy.selection
#print axioms from_actions
#check @from_actions
end ThreeEdges
