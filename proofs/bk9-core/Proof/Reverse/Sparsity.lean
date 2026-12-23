import Reverse.Density

/-! Edge budgets for marked nodes. All counts are actual cardinalities,
with each internal edge of a vertex set counted in both directions by e2. -/
open Finset
namespace BK9.Reverse
open K6Free
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D E M N Q : Finset V} {X Y : Finset (Finset V)} {x y : V}

def links (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :=
  ∑ v ∈ S, degIn G T v


theorem clique_deg {n : ℕ} (h : G.IsNClique n Q) (hx : x ∈ Q) :
    degIn G Q x + 1 = n :=
  (CliqueOn.degIn_add_one (G := G) (D := Q)
    (fun _ a _ b ne => h.isClique a b ne) hx).trans h.card_eq


omit [DecidableRel G.Adj] in
@[simp] theorem mem_cut : x ∈ cut X ↔ ∃ Q ∈ X, x ∈ Q := by simp [cut]


end BK9.Reverse
