import Partition.Labels

/-! # A353 v2 IV §3. Swaps at large vertices -/

namespace BK9.V3.Partition

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {B H Q P : Finset V} {x y : V}

def Large (G : SimpleGraph V) (x : V) : Prop := ∃ K, G.IsNClique 7 K ∧ x ∈ K

theorem Large.five (large : Large G x) (m : Reverse.Minimum G) (q : G.IsNClique 5 Q)
    (hx : x ∈ Q) (hy : y ∈ Q) : Large G y := by
  obtain ⟨K, seven, h⟩ := large
  obtain ⟨A, a, sub⟩ := Tips.five_in_seven m seven q (not_disjoint_iff.mpr ⟨_,h,hx⟩)
  exact ⟨A, a, sub hy⟩

/-- Two fives meeting at a large vertex cannot meet only there. -/
theorem Large.inter (large : Large G x) (m : Reverse.Minimum G)
    (q : G.IsNClique 5 Q) (p : G.IsNClique 5 P) (hx : x ∈ Q) (xp : x ∈ P) :
    2 ≤ (Q ∩ P).card := by
  obtain ⟨K, seven, h⟩ := large
  obtain ⟨A, a, sub⟩ := Tips.five_in_seven m seven q (not_disjoint_iff.mpr ⟨_,h,hx⟩)
  obtain ⟨D, d, sub'⟩ := Tips.five_in_seven m seven p (not_disjoint_iff.mpr ⟨_,h,xp⟩)
  have upper := Tips.union_ten m a d (not_disjoint_iff.mpr ⟨x, sub hx, sub' xp⟩)
  have sizes := card_union_add_card_inter A D
  rw [a.card_eq, d.card_eq] at sizes
  have eight := Tips.union_eight m a d (by omega)
  have le := card_le_card (union_subset_union sub sub')
  have count := card_union_add_card_inter Q P
  rw [q.card_eq, p.card_eq] at count
  omega

/-- If x is large and completes a four on the opposite side then any
member y of the four can fill the vacancy on x's original side. -/
theorem large_free (m : Reverse.Minimum G) (h : Valid G B H)
    (large : Large G x) (q : G.IsNClique 4 (anchors G H x))
    (hy : y ∈ anchors G H x) : Free G (insert y (B.erase x)) := by
  by_contra no
  obtain ⟨P, sub, five, yp⟩ := activation (h.left.mono (erase_subset _ _)) no
  have core := q.insert (fun _ hv => (mem_anchors.mp hv).2)
  have ymem : y ∈ insert x (anchors G H x) := mem_insert_of_mem hy
  have ly := large.five m core (mem_insert_self _ _) ymem
  have two := ly.inter m core five ymem yp
  have inc : insert x (anchors G H x) ∩ P ⊆ {y} := by
    intro z hz
    obtain ⟨inQ, zp⟩ := mem_inter.mp hz
    rcases mem_insert.mp (sub zp) with same | other
    · exact mem_singleton.mpr same
    have zh := (mem_anchors.mp ((mem_insert.mp inQ).resolve_left (mem_erase.mp other).1)).1
    exact (disjoint_left.mp h.disj (mem_erase.mp other).2 zh).elim
  have size := card_le_card inc
  rw [card_singleton] at size
  omega

/-- Every large row with deletion decrease five can swap with every
opposite contact. The incoming vertex also has deletion decrease five.
The old and new four on H have no further H attachments at the two tips. -/
theorem Primary.large_swap (h : Primary G B H) (m : Reverse.Minimum G)
    (mem : x ∈ B) (large : Large G x) (eq : cost G B = cost G (B.erase x) + 5)
    (hy : y ∈ anchors G H x) :
    Primary G (insert y (B.erase x)) ((insert x H).erase y) ∧
    cost G (insert y (B.erase x)) = cost G (B.erase x) + 5 ∧
    cost G ((insert x H).erase y) = cost G H ∧
    anchors G H y = (anchors G H x).erase y ∧ Large G y := by
  have hole : Hole H (B.erase x) x :=
    ⟨disjoint_left.mp h.disj mem, notMem_erase _ _⟩
  have old := (h.omit_vertex mem eq).flip
  obtain ⟨_, four, _⟩ := h.opposite (m.degree_le x) mem eq
  have five := four.insert (fun _ hv => (mem_anchors.mp hv).2)
  have yq : y ∈ insert x (anchors G H x) := mem_insert_of_mem hy
  obtain ⟨Q, u, small⟩ := old.four_ordinary hole (m.degree_le x) four.card_eq
  have key : insert x (anchors G H x) = Q :=
    u.only _ (insert_subset_insert x (filter_subset _ _)) five
  obtain ⟨same, swapped⟩ := old.ordinary_exchange hole u small (key ▸ yq)
  have yH := (mem_anchors.mp hy).1
  have fresh : y ∉ B.erase x :=
    fun he => disjoint_right.mp h.disj yH (mem_erase.mp he).2
  have vac : Hole (B.erase x) ((insert x H).erase y) y := ⟨fresh, notMem_erase _ _⟩
  have feasible := large_free m h.toValid large four hy
  obtain ⟨deg, gain, _, _⟩ := swapped.flip.feasible (m.degree_le y) vac feasible
  have next := swapped.flip.fill vac feasible gain.le
  have newFour := (swapped.flip.flip.hole_four (m.degree_le y) vac.flip
    (show degIn G ((insert x H).erase y) y = 4 by
      have sum := degIn_le_degree (G := G) ((insert x H).erase y ∪ B.erase x) y
      rw [degIn_union swapped.disj] at sum
      have lo := swapped.hole_lower vac.flip
      have hi := m.degree_le y
      omega))
  have inc : (insert x (anchors G H x)).erase y ⊆ anchors G ((insert x H).erase y) y := by
    intro z hz
    exact mem_anchors.mpr ⟨erase_subset_erase _
      (insert_subset_insert x (filter_subset _ _)) hz,
      five.isClique yq (mem_erase.mp hz).2 (mem_erase.mp hz).1.symm⟩
  have sameFour := eq_of_subset_of_card_le inc
    (newFour.card_eq.le.trans (five.erase_of_mem yq).card_eq.ge)
  refine ⟨next, gain, same, ?_, large.five m five (mem_insert_self _ _) yq⟩
  ext z
  constructor
  · intro hz
    obtain ⟨zh, adj⟩ := mem_anchors.mp hz
    have v : z ∈ anchors G ((insert x H).erase y) y :=
      mem_anchors.mpr ⟨mem_erase.mpr ⟨adj.ne.symm, mem_insert_of_mem zh⟩, adj⟩
    rw [← sameFour] at v
    exact mem_erase.mpr ⟨adj.ne.symm, (mem_insert.mp (mem_erase.mp v).2).resolve_left
      (fun e => hole.1 (e ▸ zh))⟩
  intro hz
  obtain ⟨ne, hit⟩ := mem_erase.mp hz
  exact mem_anchors.mpr ⟨(mem_anchors.mp hit).1, four.isClique hy hit ne.symm⟩

end BK9.V3.Partition
