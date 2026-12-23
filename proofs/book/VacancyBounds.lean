import VacancyClass
import SameLabel

/-! # The universal vertices and the two tight ends -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {s t : Sides V} {b : Bool} {x y z : V}
    {D : Finset V} {K : Key V}

noncomputable def core (G : SimpleGraph V) (D : Finset V) : Finset V := by
  classical
  exact D.filter fun v => ∀ w ∈ D, w ≠ v → G.Adj v w

omit [DecidableRel G.Adj] in
@[simp] theorem mem_core : y ∈ core G D ↔ y ∈ D ∧ ∀ w ∈ D, w ≠ y → G.Adj y w := by
  classical
  simp [core]

omit [DecidableRel G.Adj] in
theorem core_clique : G.IsClique (core G D : Set V) :=
  fun _ a _ d ne => (mem_core.mp a).2 _ (mem_core.mp d).1 ne.symm

omit [DecidableRel G.Adj] in
theorem seats (d : P.has G s b D) (f : Free G (s b)) :
    (core G D ∩ s b).card = 4 := by
  have eq : core G D ∩ s b = D ∩ s b := by
    ext v
    simp only [mem_inter,mem_core]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,fun _ => d.member f h.1 h.2⟩,h.2⟩⟩
  rw [eq,(d.occupants f).1.four.card_eq]

variable (m : Reverse.Minimum G) (p : P.Peak G s)

include m p in
theorem universal (hy : y ∈ P.holesAt G s x) (k : D ∈ P.key G s b y) :
    y ∈ core G D := by
  obtain ⟨t,w⟩ := mem_holesAt.mp hy
  have no : ¬ Free G (insert y (t b)) := fun h => notMem_empty _ ((w.free p b).mp h ▸ k)
  obtain ⟨z,d⟩ := some_turn m w.gap no
  obtain ⟨u,g,e,_⟩ := w.advance m p d
  have hit := mem_key.mp k
  have seen := transfer_record (w.start_gap.prim _).left g.eq.symm hit.1
  have inside : y ∈ u b := by
    rw [e]
    exact mem_erase.mpr ⟨fun h => w.gap.out b (h.symm ▸ d.old),mem_insert_self _ _⟩
  exact mem_core.mpr ⟨hit.2,fun _ => seen.member (g.gap.prim _).left hit.2 inside⟩

include m p in
theorem group_sub (dk : D ∈ K) : P.group G s x b K ⊆ core G D := by
  intro v hv
  obtain ⟨a,k⟩ := mem_filter.mp hv
  exact universal m p a (k.symm ▸ dk : D ∈ P.key G s b v)

theorem Walk.face (w : P.Walk G s x t y) (k : P.key G s b y = K) (dk : D ∈ K) :
    Face G (t b) (D ∩ t b) ∧ carrier G (D ∩ t b) = D ∧
    G.IsNClique 5 (insert y (D ∩ t b)) :=
  blocked w.gap w.eq (w.start_gap.prim _).left (k.symm ▸ dk)

include m p in
theorem Walk.moves (w : P.Walk G s x t y) (k : P.key G s b y = K)
    (d : Turn G (t b) y z) : z ∈ P.group G s x b K ∩ t b := by
  obtain ⟨_,u,_,_,e⟩ := w.advance m p d
  exact mem_inter.mpr ⟨u.live (e.symm.trans k),d.old⟩

/- Every occupied class moves at least once. If fewer than three
occupants can move, only the vacancy itself can be outside. -/
include m p in
theorem closed_count (dk : D ∈ K) (v : y ∈ P.group G s x b K)
    (few : (P.group G s x b K ∩ s b).card < 3) :
    (P.group G s x b K \ s b).card ≤ (P.group G s x b K ∩ s b).card := by
  obtain ⟨live,k⟩ := mem_filter.mp v
  obtain ⟨t,w⟩ := mem_holesAt.mp live
  obtain ⟨f,e,q⟩ := w.face k dk
  let F := insert y (D ∩ t b)
  let A := P.group G s x b K
  have sub : F ⊆ insert y (t b) := insert_subset_insert _ inter_subset_right
  rw [← w.count] at few
  rcases turns m w.gap sub q with all | ⟨u,hu,d,ty,tu⟩
  · exact (few.not_ge (three_of_five m q (mem_insert_self _ _)
      (fun _ a ok => Walk.moves m p w k (all _ a ok)))).elim
  have nonempty := card_pos.mpr (show (A ∩ t b).Nonempty from ⟨_,Walk.moves m p w k d⟩)
  have one : A \ t b ⊆ {y} := by
    intro z hz
    obtain ⟨za,out⟩ := mem_sdiff.mp hz
    apply mem_singleton.mpr
    by_contra ne
    have own := (w.gap.filled b z ne).resolve_left out
    have apart : Disjoint F (t (!b)) :=
      (disjoint_insert_left.mpr ⟨w.gap.out _,(w.gap.prim b).disj⟩).mono_left sub
    have small := Tight.no_third m q apart own (mem_insert_self _ _)
      (mem_erase.mp hu).2 (mem_erase.mp hu).1.symm ty tu
    have zd := mem_core.mp (group_sub m p dk za)
    have inc : D ∩ t b ⊆ anchors G F z := fun u a =>
      mem_anchors.mpr ⟨mem_insert_of_mem a,zd.2 _ (mem_inter.mp a).1
        (fun eq => out (eq ▸ (mem_inter.mp a).2))⟩
    exact small.not_ge (f.four.card_eq.ge.trans (card_le_card inc))
  have cap := card_le_card one
  rw [card_singleton] at cap
  have a := card_sdiff_add_card_inter A (t b)
  have c := card_sdiff_add_card_inter A (s b)
  have eq : (A ∩ t b).card = (A ∩ s b).card := w.count b K
  change (A \ s b).card ≤ (A ∩ s b).card
  omega

end ThreeEdges.Support.Policy
