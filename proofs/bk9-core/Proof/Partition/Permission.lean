import Partition.Bridges
import OneMissing
import NoSecondFive

/-! # A353 v2 IV §3. Permission tests at ordinary and nonordinary releases -/

namespace BK9.V3.Partition

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {B H Q R : Finset V} {x y z : V}

def Completes (G : SimpleGraph V) (R : Finset V) (w : V) : Prop :=
  ∀ v ∈ R, G.Adj w v

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem Completes.outside (c : Completes G R x) : x ∉ R :=
  fun h => (c x h).ne rfl

/-- Permission for a release at Q requires that no outsider misses just y. -/
def Permitted (G : SimpleGraph V) (Q : Finset V) (y : V) : Prop :=
  ∀ w, w ∉ Q → Completes G (Q.erase y) w → G.Adj w y

theorem permission_unique (m : Reverse.Minimum G) (q : G.IsNClique 5 Q)
    (hy : y ∈ Q) (hz : z ∈ Q) (a : ¬ Permitted G Q y) (b : ¬ Permitted G Q z) : y = z := by
  unfold Permitted at a b
  push Not at a b
  obtain ⟨u, hu, cu, miss⟩ := a
  obtain ⟨v, hv, cv, no⟩ := b
  exact Tips.one_missing m q (.inl le_rfl) hu hv hy hz miss no
    (fun k hk ne => cu k (mem_erase.mpr ⟨ne,hk⟩))
    (fun k hk ne => cv k (mem_erase.mpr ⟨ne,hk⟩))

omit [Fintype V] [DecidableRel G.Adj] in
/-- Every completion of the new four is in the old four or completes it. -/
theorem Permitted.shrink (ok : Permitted G Q y) (q : G.IsNClique 5 Q)
    {w : V} (mem : w ∈ Q.erase y ∨ Completes G (Q.erase y) w) :
    w ∈ Q.erase x ∨ Completes G (Q.erase x) w := by
  by_cases inQ : w ∈ Q
  · by_cases ne : w = x
    · subst w
      exact Or.inr fun v hv => q.isClique inQ (mem_erase.mp hv).2 (mem_erase.mp hv).1.symm
    exact Or.inl (mem_erase.mpr ⟨ne,inQ⟩)
  have after := mem.resolve_left (fun h => inQ (mem_erase.mp h).2)
  right
  intro v hv
  by_cases eq : v = y
  · subst v
    exact ok w inQ after
  exact after v (mem_erase.mpr ⟨eq, (mem_erase.mp hv).2⟩)

/-- At degree five on one side all other neighbours lie on the opposite side. -/
theorem Primary.no_extra (h : Primary G B H) (bound : G.degree x ≤ 9)
    (hx : Hole B H x) (deg : degIn G B x = 5) (adj : G.Adj x y) (out : y ∉ B) :
    y ∈ H := by
  by_contra miss
  have ne : y ∉ B ∪ H := fun m => (mem_union.mp m).elim out miss
  have sub : insert y (anchors G (B ∪ H) x) ⊆ anchors G univ x :=
    insert_subset (mem_anchors.mpr ⟨mem_univ _, adj⟩) (filter_subset_filter _ (subset_univ _))
  have le := card_le_card sub
  rw [card_insert_of_notMem (fun hm => ne (mem_anchors.mp hm).1)] at le
  change degIn G (B ∪ H) x + 1 ≤ degIn G univ x at le
  rw [degIn_union h.disj, degIn_univ] at le
  have := h.flip.hole_lower hx.flip
  omega

theorem Primary.nonordinary_opposite (h : Primary G B H) (bound : G.degree x ≤ 9)
    (hx : Hole B H x) (no : ¬ Free G (insert x B))
    (big : cost G (insert x B) = cost G B + 5) :
    degIn G B x = 5 ∧ G.IsNClique 4 (anchors G H x) := by
  have lo := h.activation_gain hx no
  have hi := h.hole_upper bound hx
  have four := h.flip.hole_lower hx.flip
  have sum := degIn_le_degree (G := G) (B ∪ H) x
  rw [degIn_union h.disj] at sum
  exact ⟨by omega, h.flip.hole_four bound hx.flip (by omega)⟩

/-- A nonordinary release is automatically permitted on every activated five. -/
theorem Primary.permission (h : Primary G B H) (m : Reverse.Minimum G)
    (hx : Hole B H x) (sub : Q ⊆ insert x B) (q : G.IsNClique 5 Q)
    (big : cost G (insert x B) = cost G B + 5)
    (hy : y ∈ Q) (ne : x ≠ y) (ok : Free G ((insert x B).erase y)) :
    Permitted G Q y := by
  have xq := five_mem h.left sub q
  have xf := mem_erase.mpr ⟨ne,xq⟩
  have core : G.IsNClique 4 (Q.erase y) := q.erase_of_mem hy
  obtain ⟨deg, opposite⟩ := h.nonordinary_opposite (m.degree_le x) hx
    (fun free => free Q sub q) big
  intro w out hit
  by_contra miss
  have off : w ∉ B := by
    intro wb
    apply ok _ _ (core.insert hit)
    exact insert_subset (mem_erase.mpr ⟨fun e => out (e.symm ▸ hy),mem_insert_of_mem wb⟩)
      (erase_subset_erase _ sub)
  have adj := (hit x xf).symm
  have wh := h.no_extra (m.degree_le x) hx deg adj off
  have wa := mem_anchors.mpr (show w ∈ H ∧ G.Adj x w from ⟨wh,adj⟩)
  have disj : Disjoint (anchors G H x \ {w}) ((Q.erase y) ∪ {w,y}) := by
    apply disjoint_left.mpr
    intro v hv hmem
    obtain ⟨mem, neq⟩ := mem_sdiff.mp hv
    have vnot : v ∉ Q := fun hq =>
      disjoint_left.mp (disjoint_insert_left.mpr ⟨hx.2, h.disj⟩)
        (sub hq) (mem_anchors.mp mem).1
    rcases mem_union.mp hmem with vf | pair
    · exact vnot (mem_erase.mp vf).2
    rcases mem_insert.mp pair with rfl | vy
    · exact neq (mem_singleton_self _)
    exact vnot ((mem_singleton.mp vy).symm ▸ hy)
  apply Tips.no_second_five m core (fun e : w = y => out (e.symm ▸ hy)) miss hit
    (fun v hv => q.isClique hy (mem_erase.mp hv).2 (mem_erase.mp hv).1.symm) xf disj
  rw [sdiff_singleton_eq_erase, insert_erase wa]
  exact opposite.insert (fun _ hv => (mem_anchors.mp hv).2)

end BK9.V3.Partition
