import FramesBase

/-! # XIV §1. The centre rows and their two exterior contacts -/

namespace BK9.V3.Partition
open Finset HighLabels Direct
variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj] {W D A B Q R : Finset V}
  {x y z u v a b i w : V} {p q : Position V}
  {K : SimpleGraph V} [DecidableRel K.Adj] {t : V → Finset V} {f : V → V}

namespace FrameTip
variable (h : FrameTip G J p q D W A x y w)
include h

theorem opposite (hu : u ∈ completions G (insert x A)) :
    u ∈ anchors G q.B x ∧ degIn G (q.B \ anchors G q.B x) u = 0 :=
  h.full.protected_exit h.stable.primary.flip h.tied.filled.flip h.min h.high.1
    h.high.2.ge h.rows h.paired.left h.paired.xr (mem_completions.mp hu)

theorem b_four : completions G (insert x A) ⊆ anchors G q.B x :=
  fun _ h' => (h.opposite h').1

theorem outside_label : x ∉ completions G (insert x A) := fun e =>
  (mem_completions.mp e).outside h.paired.xr

theorem number : 1 ≤ (completions G (insert x A)).card ∧
    (completions G (insert x A)).card ≤ 2 := by
  have wm := mem_completions.mpr h.chosen
  refine ⟨card_pos.mpr ⟨w,wm⟩,?_⟩
  by_cases one : ∀ u ∈ completions G (insert x A), u = w
  · have e := card_le_card (show completions G (insert x A) ⊆ {w} from
      fun _ h' => mem_singleton.mpr (one _ h'))
    simp at e
    omega
  push Not at one
  obtain ⟨u,hu,ne⟩ := one
  have d : Double G (anchors G q.B x) (insert x A) w x u :=
    ⟨h.paired.flip h.min,mem_completions.mp hu,ne⟩
  refine le_trans ?_ (card_pair ne.symm).le
  apply card_le_card
  intro v hv
  rw [mem_insert,mem_singleton]
  exact d.exact_right h.min (mem_completions.mp hv)

theorem off : Disjoint A (anchors G q.B x) :=
  h.paired.sep.mono_left (subset_insert ..)

theorem center_full (hu : u ∈ insert x (completions G (insert x A)))
    (ha : a ∈ A ∪ (anchors G q.B x \ completions G (insert x A))) : G.Adj u a := by
  rcases mem_insert.mp hu with rfl | c <;> rcases mem_union.mp ha with l | r
  · exact h.full.edges (h.term.first _ l)
  · exact (mem_anchors.mp (mem_sdiff.mp r).1).2
  · exact mem_completions.mp c _ (mem_insert_of_mem l)
  exact h.paired.right.isClique (h.b_four c) (mem_sdiff.mp r).1
    (fun eq => (mem_sdiff.mp r).2 (eq ▸ c))

theorem b_neighbour (hu : u ∈ insert x (completions G (insert x A))) (hb : b ∈ q.B)
    (e : G.Adj u b) : b ∈ anchors G q.B x := by
  rcases mem_insert.mp hu with rfl | c
  · exact mem_anchors.mpr ⟨hb,e⟩
  by_contra miss
  exact (Nat.ne_of_gt (degIn_pos_iff.mpr ⟨b,mem_sdiff.mpr ⟨hb,miss⟩,e⟩))
    (h.opposite c).2

theorem center_cover (hu : u ∈ insert x (completions G (insert x A))) (e : G.Adj u a)
    (out : a ∉ insert x (completions G (insert x A))) :
    a ∈ A ∪ (anchors G q.B x \ completions G (insert x A)) ∨
      a ∈ anchors G (q.H \ insert x A) u := by
  by_cases aa : a ∈ A
  · exact .inl (mem_union_left _ aa)
  rcases h.tied.filled a with hb | ha
  · exact .inl (mem_union_right _ (mem_sdiff.mpr ⟨h.b_neighbour hu hb e,
      fun ac => out (mem_insert_of_mem ac)⟩))
  exact .inr (mem_anchors.mpr ⟨mem_sdiff.mpr ⟨ha,fun k =>
    out (mem_insert.mpr (.inl ((mem_insert.mp k).resolve_right aa)))⟩,e⟩)

theorem card_pair_ext (hu : u ∈ insert x (completions G (insert x A))) :
    (anchors G (q.H \ insert x A) u).card = 2 := by
  have sub : A ⊆ q.H.erase x := fun v hv =>
    mem_erase.mpr ⟨(h.term.first _ hv).ne.symm,h.rows (mem_insert_of_mem hv)⟩
  have five : degIn G (q.H.erase x) u = 5 := by
    rcases mem_insert.mp hu with rfl | c
    · have eq : anchors G (q.H.erase u) u = anchors G q.H u := by
        ext v
        rw [mem_anchors,mem_anchors,mem_erase]
        exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨h.2.ne.symm,h.1⟩,h.2⟩⟩
      rw [degIn,eq,← h.saturation]
      exact h.high.2
    obtain ⟨i,lab⟩ := h.record
    exact ((h.marked lab).swap h.min h.stable.flip.toGood (mem_completions.mp c)).contacts
  have eq : anchors G A u = A := eq_of_subset_of_card_le (filter_subset ..) (card_le_card
    (show A ⊆ anchors G A u from fun _ h' => mem_anchors.mpr
      ⟨h',h.center_full hu (mem_union_left _ h')⟩))
  have le := degIn_union (G := G) (disjoint_sdiff (s := A) (t := q.H.erase x)) u
  have same : q.H.erase x \ A = q.H \ insert x A := by
    ext z
    simp only [mem_sdiff,mem_erase,mem_insert];tauto
  rw [union_sdiff_of_subset sub,five,same,degIn,eq,h.term.size] at le
  change degIn G (q.H \ insert x A) u = 2
  omega

theorem away_mate (hu : u ∈ insert x (completions G (insert x A))) : ¬ G.Adj u y := by
  rcases mem_insert.mp hu with rfl | c
  · exact fun e => h.term.missing (h.agrees h.mate_high.mem e).2
  exact fun e => h.mate_misses (h.b_four c) e.symm

theorem centre : Direct.Centre G (insert x (completions G (insert x A)))
    (A ∪ (anchors G q.B x \ completions G (insert x A))) (anchors G (q.H \ insert x A)) := by
  refine ⟨?_,?_,fun _ i => (h.card_pair_ext i).le,fun _ hu _ => h.center_cover hu,
    fun _ hu _ => h.center_full hu⟩
  · rw [card_insert_of_notMem h.outside_label];exact Nat.succ_le_succ h.number.1
  rw [card_union_of_disjoint (h.off.mono_right sdiff_subset),card_insert_of_notMem h.outside_label,
    h.term.size]
  have := card_sdiff_add_card_eq_card h.b_four
  rw [h.paired.right.card_eq] at this
  omega

end FrameTip
end BK9.V3.Partition
