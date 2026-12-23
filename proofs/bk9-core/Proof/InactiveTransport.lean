import InactiveDescent
import ThreeTipsBounds

/-! XII §§3–4 at a given witness. Only two local estimates use VIII.
The type-U set and the labels of the witness are determined independently. -/
namespace BK9.V3.Partition
open Finset Static HighLabels
variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj] {W D U Q R : Finset V}
  {T : V → Finset V} {x y z u v a b i : V} {p q : Position V}


/-- VIII §§2–4 at the low vertices of this specific witness. -/
abbrev LowReceipts (G J : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel J.Adj]
    (q : Position V) (W : Finset V) :=
  ∀ v ∈ lowPart J 4 W,
    Inactive.incoming J W (activeGroups G J q.B W (typeURows G J q W)) (typeURows G J q W) v ≤ 2

namespace Witness
variable (w : Witness G (q.H \ D) J W) (m : Reverse.Minimum G) (t : Tied G p q)
    (decl : Declared G q D) (sep : StartSeparation G p q D)
include w m t decl sep

theorem off_of_starts : OffSeparation G J q W := by
  obtain ⟨_,s⟩ := w.typeU_groups m t decl
  exact fun x hx y hy ox oy e => sep x y (s.off_start hx ox) (s.off_start hy oy) (w.edges e)

theorem labels_of_starts : HighLabels J W (protectedFours q J W) :=
  w.high_labels m t (w.off_of_starts m t decl sep)


end Witness

/-- Off-label highs in J on W, in the notation of the marked reduction. -/
noncomputable abbrev movingHighs (q : Position V) (J : SimpleGraph V) [DecidableRel J.Adj] (W : Finset V) :=
  highs J W \ protectedSet J W (protectedFours q J W)

theorem mem_movingHighs : x ∈ movingHighs q J W ↔ OffHigh J W (protectedFours q J W) x := by
  rw [movingHighs,mem_sdiff,protected_iff,off_high_iff]
  constructor
  · rintro ⟨h,k⟩
    have hi : HighAt J W x := mem_filter.mp h
    exact ⟨hi,by_contra fun n => k ⟨hi,n⟩⟩
  exact fun h => ⟨mem_filter.mpr h.1,fun k => k.2 h.2⟩

namespace Descent
variable (d : Descent G J q D W)
include d


end Descent
end BK9.V3.Partition
