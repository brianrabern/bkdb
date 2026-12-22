import InactiveTransport
import HistoriesTerminal

/-! XII §4 over the chosen VII family. Separation and the low cap are
applied at the state in question only. No such premise is asserted along
an entire path to a joint maximum. -/
namespace BK9.V3.Partition
open Finset Static HighLabels
variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj] {W D U Q R : Finset V}
  {T : V → Finset V} {x y z u v a b i : V} {p q : Position V}


theorem Witness.full_contacts (w : Witness G (q.H \ D) J W) (m : Reverse.Minimum G)
    (t : Tied G p q) (hx : HighAt J W x) :
    anchors J W x = anchors G q.H x ∧
    anchors J W x = anchors G (q.H \ D) x ∧
    ∀ u ∈ D, ¬G.Adj x u ∨ u ∉ q.H := by
  have sat := ((w.enlarge sdiff_subset).saturated (t.stable m).primary.flip
    (m.degree_le _) hx.1 hx.2.ge).2.2.1
  refine ⟨sat,Subset.antisymm ((w.anchors_le _).trans (filter_subset_filter _ w.sub)) ?_,?_⟩
  · rw [sat]
    exact filter_subset_filter _ sdiff_subset
  intro u hu
  apply or_iff_not_imp_right.mpr
  intro uh e
  have h : u ∈ anchors G q.H x := mem_anchors.mpr ⟨by_contra uh,e⟩
  rw [← sat] at h
  exact (mem_sdiff.mp (w.sub (mem_anchors.mp h).1)).2 hu

variable {L : Lift V}

theorem Stage.high_avoids (s : Stage G p D L) (m : Reverse.Minimum G)
    (w : Witness G (L.state.H \ D) J W) (hx : HighAt J W x) :
    ∀ u ∈ D, ¬ G.Adj x u := by
  intro u hu
  exact ((w.full_contacts m s.tied hx).2.2 u hu).resolve_right (not_not.mpr (s.declared.sub hu))

theorem Stage.descent_of_estimates (s : Stage G p D L) (m : Reverse.Minimum G)
    (w : Witness G (L.state.H \ D) J W) (sep : StartSeparation G p L.state D)
    (cap : LowReceipts G J L.state W)
    (exclude : ∀ (K : SimpleGraph V) [DecidableRel K.Adj] (X : Finset V)
      (P : Finset (Finset V)), Static K X P → False) :
    Descent G J L.state D W :=
  w.descent_of_estimates m s.tied s.declared sep cap exclude

end BK9.V3.Partition

namespace BK9.V3.Histories
open Finset Relation BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {p : Position V} {L : Lift V} {D : Finset V}

/-- At a state satisfying the two estimates for VIII, every critical witness
admits descent. Existence is witnessed by an actual supported graph. -/
theorem Compelled.split_witness (h : Compelled G p D L) (m : Reverse.Minimum G)
    (sep : StartSeparation G p L.state D)
    (caps : ∀ (J : SimpleGraph V) [DecidableRel J.Adj] (W : Finset V),
      Witness G (L.state.H \ D) J W → LowReceipts G J L.state W)
    (exclude : ∀ (K : SimpleGraph V) [DecidableRel K.Adj] (X : Finset V)
      (P : Finset (Finset V)), Static K X P → False) :
    (∀ (J : SimpleGraph V) [DecidableRel J.Adj] (W : Finset V),
      Witness G (L.state.H \ D) J W → Descent G J L.state D W) ∧
    ∃ (J : SimpleGraph V) (_ : DecidableRel J.Adj) (W : Finset V),
      Descent G J L.state D W ∧ ∀ ⦃u v⦄, J.Adj u v → u ∈ W ∧ v ∈ W := by
  classical
  have all (J : SimpleGraph V) [DecidableRel J.Adj] (W : Finset V)
      (w : Witness G (L.state.H \ D) J W) :=
    h.toStage.descent_of_estimates m w sep (caps J W w) exclude
  obtain ⟨J,W,w,edges⟩ := h.witness
  exact ⟨fun J _ W => all J W,J,_,W,all J W w,edges⟩

theorem terminal_descent (m : Reverse.Minimum G)
    (exclude : ∀ (K : SimpleGraph V) [DecidableRel K.Adj] (X : Finset V)
      (P : Finset (Finset V)), Static K X P → False) :
    ∃ p D L, ∀ K, ReflTransGen (Transit G p D) L K →
      Compelled G p D K ∧
      (StartSeparation G p K.state D → ∀ (J : SimpleGraph V) [DecidableRel J.Adj]
        (W : Finset V), Witness G (K.state.H \ D) J W →
        LowReceipts G J K.state W → Descent G J K.state D W) := by
  obtain ⟨p,D,L,h⟩ := compelled_exists m
  exact ⟨p,D,L,fun K path => ⟨h _ path,fun sep _ _ _ w cap =>
    (h K path).toStage.descent_of_estimates m w sep cap exclude⟩⟩

end BK9.V3.Histories
