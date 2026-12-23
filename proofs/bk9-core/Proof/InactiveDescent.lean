import InactiveLabels
import ProtectedReduction
import ThreeTipsInputs

/-! XII §4. Apply the descent to a witness of the side with declarations removed.
The only change when applying saturation is the ambient side. No vertex or
edge of the witness is enlarged. -/
namespace BK9.V3.Partition
open Finset Static HighLabels
variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj] {W D U Q R : Finset V}
  {T : V → Finset V} {x y z u v a b i : V} {p q : Position V}

variable {Z : Finset V} {f : V → V}

namespace Witness
variable (w : Witness G (q.H \ D) J W) (m : Reverse.Minimum G) (t : Tied G p q)
  (sep : OffSeparation G J q W) (ore : FiveOreOn J W)
include w m t sep ore

theorem low_splits : LowSplitOn J W :=
  ore.low_split w.critical ((w.enlarge sdiff_subset).critical_cap
    (t.stable m).primary.flip m.degree_le) (w.squares m t sep)

/-- All ambient eights are excluded at highs, including protected and inactive highs. -/
theorem no_ambient_eight (hx : HighAt J W x) (xq : x ∈ Q) (eight : G.IsNClique 8 Q) : False :=
  (w.enlarge sdiff_subset).no_high_eight m (t.stable m).primary.flip t.filled.flip
    (w.high_labels m t sep) ore hx xq eight

theorem completion_bound (hx : HighAt J W x) : (highGroup G q.B x).card ≤ 3 := by
  have full := w.enlarge (show q.H \ D ⊆ q.H from sdiff_subset)
  have hi : High G q.H x := ⟨J,W,full,hx.1,_,hx.2.ge⟩
  have le := (full.completion_group m t hx.1 hx.2.ge).2.1
  by_contra! big
  have size : (highGroup G q.B x).card = 4 := by omega
  obtain ⟨X,c,h,_,_,count⟩ := hi.group_large m t (hi.four_group m t size).1
  exact w.no_ambient_eight m t sep ore hx h ⟨c.clique,by omega⟩


end Witness

/-- S11 conclusions for the original witness. The particular set U and its
type-U records are no longer needed in these outputs. -/
structure Descent (G J : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel J.Adj]
    (q : Position V) (D W : Finset V) : Prop where
  witness : Witness G (q.H \ D) J W
  labels : HighLabels J W (protectedFours q J W)
  covered : SquareCovered J W
  splits : LowSplitOn J W
  no_eight : ∀ x, HighAt J W x → ∀ Q, x ∈ Q → ¬G.IsNClique 8 Q
  size : ∀ x, HighAt J W x → (highGroup G q.B x).card ≤ 3
  cap : ∀ x ∈ W, degIn J W x ≤ 5

theorem Witness.descent (w : Witness G (q.H \ D) J W) (m : Reverse.Minimum G)
    (t : Tied G p q) (sep : OffSeparation G J q W) (ore : FiveOreOn J W) :
    Descent G J q D W :=
  ⟨w,w.high_labels m t sep,w.squares m t sep,w.low_splits m t sep ore,
   fun _ hx _ h => w.no_ambient_eight m t sep ore hx h,
   fun _ hx => w.completion_bound m t sep ore hx,
   (w.enlarge sdiff_subset).critical_cap (t.stable m).primary.flip m.degree_le⟩

namespace Descent
variable (d : Descent G J q D W)
include d

theorem ore : FiveOreOn J W := d.splits.ore

theorem all_protected :
    ∃ (tri : V → Finset V) (mate : V → V) (K : SimpleGraph V)
      (_ : DecidableRel K.Adj) (R : Finset V),
      ProtectedReduction J W (protectedFours q J W) tri mate K R :=
  d.labels.contract d.witness.critical d.ore d.cap


end Descent

namespace WitnessGroups
variable (s : WitnessGroups G J p q D W U T)
include s


end WitnessGroups
end BK9.V3.Partition
