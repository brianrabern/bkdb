import FramesCentre

/-! # XIV §§1,3. Realizing Direct.Frame and Direct.Positioned at each tip -/

namespace BK9.V3.Partition
open Finset HighLabels Direct
variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj] {W D A B Q R : Finset V}
  {x y z u v a b i w : V} {p q : Position V}
  {K : SimpleGraph V} [DecidableRel K.Adj] {t : V → Finset V} {f : V → V}

namespace FrameTip
variable (h : FrameTip G J p q D W A x y w)
include h

theorem cross_left (ha : a ∈ A) : ∃ b ∈ anchors G q.B x \ completions G (insert x A),
    ¬ G.Adj a b := by
  by_contra! all
  apply h.nontransfer ha
  intro b hb
  by_cases c : b ∈ completions G (insert x A)
  · exact (mem_completions.mp c _ (mem_insert_of_mem ha)).symm
  exact all _ (mem_sdiff.mpr ⟨hb,c⟩)

theorem cross_right (hb : b ∈ anchors G q.B x \ completions G (insert x A)) :
    ∃ a ∈ A, ¬ G.Adj a b := by
  by_contra! all
  obtain ⟨k,out⟩ := mem_sdiff.mp hb
  apply out
  apply mem_completions.mpr
  intro z hz
  rcases mem_insert.mp hz with rfl | l
  · exact (mem_anchors.mp k).2.symm
  exact (all _ l).symm

theorem block_eq : insert y (insert x (completions G (insert x A)) ∪
    (A ∪ (anchors G q.B x \ completions G (insert x A)))) =
    insert x (insert y A) ∪ anchors G q.B x := by
  rw [insert_union,← union_assoc,union_comm (completions ..),union_assoc,
    union_sdiff_of_subset h.b_four,insert_union,insert_union,insert_comm]

theorem avoids (ha : a ∈ q.H) (out : a ∉ insert x (insert y A)) :
    a ∉ insert x (insert y A) ∪ anchors G q.B x := by
  intro k
  exact disjoint_right.mp h.stable.primary.disj ha
    (mem_anchors.mp ((mem_union.mp k).resolve_left out)).1

theorem edge_out (hu : u ∈ insert x (completions G (insert x A)))
    (ha : a ∈ anchors G (q.H \ insert x A) u) :
    G.Adj u a ∧ a ∉ insert x (insert y A) ∪ anchors G q.B x := by
  obtain ⟨k,e⟩ := mem_anchors.mp ha
  obtain ⟨own,off⟩ := mem_sdiff.mp k
  refine ⟨e,h.avoids own ?_⟩
  have ne : a ≠ y := by rintro rfl;exact h.away_mate hu e
  simp only [mem_insert] at off ⊢
  tauto

theorem exterior : anchors G (q.H \ insert x A) x = anchors J (LowTriangle.rest W A x y) x := by
  ext a
  rw [mem_anchors,mem_anchors]
  constructor
  · rintro ⟨k,e⟩
    obtain ⟨own,off⟩ := mem_sdiff.mp k
    obtain ⟨aw,adj⟩ := h.agrees own e
    have ne : a ≠ y := by rintro rfl;exact h.term.missing adj
    refine ⟨mem_sdiff.mpr ⟨aw,?_⟩,adj⟩
    simp only [mem_insert] at off ⊢
    tauto
  rintro ⟨k,e⟩
  obtain ⟨aw,off⟩ := mem_sdiff.mp k
  refine ⟨mem_sdiff.mpr ⟨h.full.sub aw,?_⟩,h.full.edges e⟩
  simp only [mem_insert] at off ⊢
  tauto

omit h in
noncomputable def frame (s : FrameTip G J p q D W A x y w) : Direct.Frame G A x y where
  T := insert x (completions G (insert x A))
  B := anchors G q.B x \ completions G (insert x A)
  w := w
  E := anchors G (q.H \ insert x A)
  centre := s.centre
  upper := by rw [card_insert_of_notMem s.outside_label];exact Nat.succ_le_succ s.number.2
  triangle := ⟨fun _ ha _ hb ne => s.full.edges (s.term.clique _ ha _ hb ne),s.term.size⟩
  five := by
    rw [insert_union,union_sdiff_of_subset s.b_four]
    exact s.paired.right.insert s.paired.xp
  separate := s.off.mono_right sdiff_subset
  tip := mem_insert_self ..
  other := mem_insert_of_mem (mem_completions.mpr s.chosen)
  ne := (mem_anchors.mp s.paired.wp).2.ne
  yout := by
    have miss : y ∉ insert x A ∪ anchors G q.B x := by
      rw [mem_union,mem_insert]
      exact fun k => k.elim (fun e => e.elim s.term.ne.symm s.term.y_out)
        (fun i => s.away_mate (mem_insert_self ..) (mem_anchors.mp i).2)
    rw [insert_union,← union_assoc,union_comm (completions ..),union_assoc,
      union_sdiff_of_subset s.b_four]
    rwa [insert_union] at miss
  touch := fun _ ha => s.full.edges (s.term.second _ ha)
  ext := by rw [s.block_eq];exact fun _ hu _ => s.edge_out hu
  pair := fun _ hu => s.card_pair_ext hu
  cross := fun _ hb => s.cross_right hb

theorem block : h.frame.block = insert x (insert y A) ∪ anchors G q.B x := h.block_eq

theorem positioned : Direct.Positioned J W h.frame := by
  refine ⟨?_,h.exterior,fun _ i _ j => h.clean (mem_sdiff.mp i).1 (mem_sdiff.mp i).2 j,
    fun _ i => h.cross_left i⟩
  intro v hv
  rw [Direct.Frame.base,h.block]
  exact mem_sdiff.mpr ⟨mem_univ _,h.avoids (h.full.sub (mem_sdiff.mp hv).1) (mem_sdiff.mp hv).2⟩

end FrameTip
end BK9.V3.Partition
