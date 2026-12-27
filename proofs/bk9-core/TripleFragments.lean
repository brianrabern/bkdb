import Mathlib.Data.Nat.Basic

/-! A boundary calculation for Ore compositions in a graph made from
triangles and rows. The translation of a graph into a trace is given in
docs/TRIANGLE_LEDGER.md. A trace retains only the information needed
for the descent, and may forget either child when the other suffices. -/
namespace TripleFragments

/-- T is true on the triangle vertices. In particular an edge not
in a triangle can never join two T vertices. -/
structure Rules (V : Type*) where
  adj : V → V → Prop
  T : V → Prop
  unique : ∀ {x y z w}, adj x y → adj x z → adj y z →
    adj x w → adj y w → z = w
  triangle : ∀ {x y z}, adj x y → adj x z → adj y z → T x ∧ T y ∧ T z
  common : ∀ {x y}, adj x y → T x → T y → ∃ z, adj x z ∧ adj y z

variable {V : Type*} (G : Rules V)

/-- K4, K4 minus an edge and K4 with one vertex split in two
all exhibit the following five edges on four distinct vertices. -/
def Diamond : Prop :=
  ∃ x y z w, z ≠ w ∧ G.adj x y ∧ G.adj x z ∧ G.adj y z ∧ G.adj x w ∧ G.adj y w

theorem no_diamond : ¬ Diamond G := by
  rintro ⟨_,_,_,_,n,a,b,c,d,e⟩
  exact n (G.unique a b c d e)

def Pendant (v : V) := ∃ t, G.adj v t ∧ G.T t ∧ ¬ ∃ z, G.adj v z ∧ G.adj t z

theorem outside {v : V} (h : Pendant G v) : ¬ G.T v := by
  obtain ⟨t,vt,tt,n⟩ := h
  exact fun a => n (G.common vt a tt)

inductive Kind where
  | whole
  | erased
  | fork (opposite : Prop)
  | split
  | three (someTriangle : Prop)

/-- Necessary transitions. In the joint case both contacts on
each side are separated. The untouched joint has the same label
in the two traces. -/
inductive Trace : Kind → Prop where
  | diamond (k : Kind) (h : Diamond G) : Trace k
  | forkBase (x y z : V) (xy : G.adj x y) (xz : G.adj x z) (yz : G.adj y z) :
      Trace (.fork (G.T x))
  | threeBase (x y z : V) (a : Pendant G x) (b : Pendant G y) (c : Pendant G z) :
      Trace (.three (G.T x ∨ G.T y ∨ G.T z))
  | keepEdge (k : Kind) (child : Trace .erased) : Trace k
  | keepSplit (k : Kind) (child : Trace .split) : Trace k
  | joint (k : Kind) (other : Prop)
      (left : Trace (.fork other)) (right : Trace (.three other)) : Trace k

def Allowed : Kind → Prop
  | .fork t => t
  | .three t => ¬ t
  | _ => False

theorem descent {k : Kind} (h : Trace G k) : Allowed k := by
  induction h with
  | diamond k h => exact (no_diamond G h).elim
  | forkBase _ _ _ a b c => exact (G.triangle a b c).1
  | threeBase _ _ _ a b c =>
    exact fun h => h.elim (outside G a) (fun h' => h'.elim (outside G b) (outside G c))
  | keepEdge _ _ ih => exact False.elim ih
  | keepSplit _ _ ih => exact False.elim ih
  | joint _ _ _ _ l r => exact False.elim (r l)

theorem excluded (h : Trace G .whole) : False := descent G h

/-- Degrees at a joint before any later cut. In the only case
where neither side is intact, both contribute exactly two. -/
theorem joint_degrees {a b : ℕ} (degree : a+b ≤ 4) (edgeCut : 2 ≤ a)
    (splitCut : 2 ≤ b) : a = 2 ∧ b = 2 := by omega

/-- At a fork the split endpoint had degree three before its edge
was erased. If it was a joint, exactly one edge came from the
split side. -/
theorem fork_degrees {a b : ℕ} (degree : a+b = 3) (left : 2 ≤ a)
    (right : 1 ≤ b) : a = 2 ∧ b = 1 := by omega

theorem strict_density {t p q n e : ℕ} (vertices : n+q = p+3*t)
    (edges : e+2*q = 3*p+3*t) (ky : 5*n ≤ 3*e+2)
    (equality : 5*n = 3*e+2 → q = 0 → Trace G .whole) :
    6*t < 4*p+2 := by
  apply Classical.byContradiction
  intro h
  exact excluded G (equality (by omega) (by omega))

#print axioms excluded
#print axioms strict_density
end TripleFragments
