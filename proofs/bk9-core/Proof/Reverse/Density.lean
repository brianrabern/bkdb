import Reverse.Split

/-! The optimisation in A-089 §2, with twice the undirected edge counts.
No clique-intersection theorem is needed for the lattice or the strict estimate. -/
open Finset
namespace BK9.Reverse
open K6Free

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D E Q R : Finset V} {X Y : Finset (Finset V)}

/-- Five members of a six-clique forming the entire trace of its part on D.
On graphs satisfying A-045, intersecting six-cliques are in one part. -/
def Node (G : SimpleGraph V) (D Q : Finset V) : Prop :=
  Q ⊆ D ∧ G.IsNClique 5 Q ∧ ∃ K, G.IsNClique 6 K ∧ Q ⊆ K ∧
    ∀ L, G.IsNClique 6 L → ¬ Disjoint L K → L ∩ D ⊆ Q

def Nodes (G : SimpleGraph V) (D : Finset V) (X : Finset (Finset V)) : Prop :=
  ∀ Q ∈ X, Node G D Q

def cut (X : Finset (Finset V)) := X.biUnion id
def keep (D : Finset V) (X : Finset (Finset V)) := D \ cut X


def score (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) (X : Finset (Finset V)) :=
  e2 G (keep D X) + 24 * X.card

structure Peak (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V)
    (X : Finset (Finset V)) : Prop where
  nodes : Nodes G D X
  best : ∀ Y, Nodes G D Y → score G D Y ≤ score G D X

structure Marks (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V)
    (X : Finset (Finset V)) : Prop extends Peak G D X where
  few : ∀ Y, Peak G D Y → X.card ≤ Y.card

/-- Ordered pairs make supermodularity a statement about inclusions. -/
def arcs (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) :=
  (D ×ˢ D).filter fun e => G.Adj e.1 e.2

omit [DecidableEq V] in
@[simp] theorem mem_arcs {e : V × V} : e ∈ arcs G D ↔ e.1 ∈ D ∧ e.2 ∈ D ∧ G.Adj e.1 e.2 := by
  simp [arcs,and_assoc]


variable [Fintype V]

/-- Optimise D after maximising the side H. Compare all competing splits
including all markings attaining the largest retained set. -/
structure Best (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V)
    (X : Finset (Finset V)) : Prop where
  split : MaxSplit G D
  marks : Marks G D X
  minScore : ∀ E Y, MaxSplit G E → Marks G E Y → score G D X ≤ score G E Y
  minKeep : ∀ E Y, MaxSplit G E → Marks G E Y → score G E Y = score G D X →
    (keep D X).card ≤ (keep E Y).card


end BK9.Reverse
