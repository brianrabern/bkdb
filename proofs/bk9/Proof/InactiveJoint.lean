import InactiveFamily
import InactiveAgreementLabels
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

theorem descent_of_tests (w : Witness G (k.state.H \ D) J W)
    (sep : StartSeparation G p k.state D) (no : NoExternalTriple G J k.state W)
    (exclude : ∀ (K : SimpleGraph V) [DecidableRel K.Adj] (X : Finset V)
      (P : Finset (Finset V)), Static K X P → False) :
    Descent G J k.state D W :=
  j.stage.descent_of_estimates m w sep ((j.receipts_iff m w).mpr no) exclude

theorem all_witnesses_of_tests (sep : StartSeparation G p k.state D)
    (no : ∀ (J : SimpleGraph V) [DecidableRel J.Adj] (W : Finset V),
      Witness G (k.state.H \ D) J W → NoExternalTriple G J k.state W)
    (exclude : ∀ (K : SimpleGraph V) [DecidableRel K.Adj] (X : Finset V)
      (P : Finset (Finset V)), Static K X P → False) :
    (∀ (J : SimpleGraph V) [DecidableRel J.Adj] (W : Finset V),
      Witness G (k.state.H \ D) J W → Descent G J k.state D W) ∧
    ∃ (J : SimpleGraph V) (_ : DecidableRel J.Adj) (W : Finset V),
      Descent G J k.state D W ∧ ∀ ⦃u v⦄, J.Adj u v → u ∈ W ∧ v ∈ W :=
  (j.all _ j.path).split_witness m sep (fun J _ W w => (j.receipts_iff m w).mpr (no J W w)) exclude

end Joint

end BK9.V3.Partition
