import InactiveLabels
import InactiveSurvival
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

theorem split_any (e : LowTriangle J W Q x y)
    [DecidableRel (LowTriangle.reduced J W Q x y).Adj] :
    let K := LowTriangle.reduced J W Q x y
    let R := insert x (LowTriangle.rest W Q x y)
    CriticalOn K R ∧ (∀ v ∈ R, degIn K R v ≤ 5) ∧
      HighLabels K R (HighLabels.retained (protectedFours q J W) W Q x y) ∧ LowSplitOn K R :=
  (w.high_labels m t sep).any_terminal w.critical ore
    ((w.enlarge sdiff_subset).critical_cap (t.stable m).primary.flip m.degree_le) e

theorem split_family (family : TerminalFamily J W Z T f) :
    ∃ (K : SimpleGraph V) (_ : DecidableRel K.Adj) (R : Finset V),
      MarkReduction J W Z T f K R ∧
      HighLabels K R ((protectedFours q J W).filter fun Q => Q ⊆ R \ Z) := by
  have h := w.high_labels m t sep
  obtain ⟨K,inst,A,d⟩ := family.contract w.critical ore
    ((w.enlarge sdiff_subset).critical_cap (t.stable m).primary.flip m.degree_le) h.covered
  exact ⟨K,inst,A,d,d.labels_after h⟩

theorem split_protected :
    ∃ (tri : V → Finset V) (mate : V → V) (K : SimpleGraph V)
      (_ : DecidableRel K.Adj) (R : Finset V),
      ProtectedReduction J W (protectedFours q J W) tri mate K R :=
  (w.enlarge sdiff_subset).contract_labels (t.stable m).primary.flip m.degree_le
    (w.high_labels m t sep) ore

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

theorem any_family (family : TerminalFamily J W Z T f) :
    ∃ (K : SimpleGraph V) (_ : DecidableRel K.Adj) (R : Finset V),
      MarkReduction J W Z T f K R ∧
      HighLabels K R ((protectedFours q J W).filter fun Q => Q ⊆ R \ Z) := by
  obtain ⟨K,inst,A,r⟩ := family.contract d.witness.critical d.ore d.cap d.covered
  exact ⟨K,inst,A,r,r.labels_after d.labels⟩

end Descent

namespace WitnessGroups
variable (s : WitnessGroups G J p q D W U T)
include s

theorem descent_of_ore (bounds : GroupBounds G J p q D W U) (ore : FiveOreOn J W) :
    Descent G J q D W :=
  s.witness.descent s.min s.tied (s.off_separation bounds) ore

theorem descent_of_static (bounds : GroupBounds G J p q D W U)
    (exclude : ∀ (K : SimpleGraph V) [DecidableRel K.Adj] (X : Finset V)
      (P : Finset (Finset V)), Static K X P → False) : Descent G J q D W :=
  s.descent_of_ore bounds (s.ore_of_static bounds exclude)

end WitnessGroups
end BK9.V3.Partition
