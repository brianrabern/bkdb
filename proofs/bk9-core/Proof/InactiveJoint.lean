import InactiveTransport
import HistoriesTerminal
import ThreeTipsReceipts
import Partition.Joint

/-! XII §§2–4 at the actual joint maximum. The pointwise test uses
the witness edges and the ambient opposite four of each neighbour. -/
namespace BK9.V3.Partition
open Finset Static HighLabels
variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj] {W D U Q R : Finset V}
  {T : V → Finset V} {x y z u v a b i : V} {p q : Position V}

variable {l k : Lift V}

/-- The forbidden triple at a low before identifying any displays. -/
def NoExternalTriple (G J : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel J.Adj]
    (q : Position V) (W : Finset V) : Prop :=
  ∀ v ∈ lowPart J 4 W, ∀ X : Finset V, X.card = 3 →
    (∀ x ∈ X, x ∈ highs J W ∧ ¬UncountedPair G q x ∧ J.Adj v x ∧
      ¬Completes G (anchors G q.B x) v) → False

namespace Joint
variable (j : Joint G p D l k) (m : Reverse.Minimum G)
include j m

theorem receipts_iff (w : Witness G (k.state.H \ D) J W) :
    LowReceipts G J k.state W ↔ NoExternalTriple G J k.state W := by
  obtain ⟨_,s⟩ := w.typeU_groups m j.stage.tied j.stage.declared
  exact s.receipt_cap_iff


end Joint

end BK9.V3.Partition
