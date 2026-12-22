import Partition.Saturation

/-! # A353 v2 IV §2. Activations and comparisons at arbitrary releases -/

namespace BK9.V3.Partition

open Finset

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {B H A C Q L : Finset V} {x y : V}

/-- Any clique hitting a closed component lies inside it. -/
theorem clique_closed (cl : Closed G L C) (sub : Q ⊆ L)
    (complete : G.IsClique (Q : Set V)) (hx : x ∈ Q) (xc : x ∈ C) : Q ⊆ C := by
  intro y hy
  by_cases h : x = y
  · exact h ▸ xc
  exact cl x xc y (sub hy) (complete hx hy h)

/-- An edge out of the root node lies on no triangle of the tree. -/
theorem Branch.no_triangle (h : Branch G A x y) (hx : x ∈ A) {z : V} (hz : z ∈ A)
    (e : G.Adj x z) (f : G.Adj y z) : False := by
  obtain ⟨T, _, _, no, mem, only⟩ := h
  by_cases ht : z ∈ T
  · exact f.ne (only x hx no z ht e).2.symm
  exact e.ne (only z hz ht y mem f.symm).1.symm

theorem Tree.clique_inside (tree : Tree G C) (hx : x ∈ C) :
    ∃ A ⊆ C, G.IsNClique 4 A ∧ ∀ Q ⊆ C, G.IsClique (Q : Set V) →
      3 ≤ Q.card → x ∈ Q → Q ⊆ A := by
  obtain ⟨R, rc, four, xr, out⟩ := tree.root hx
  refine ⟨R, rc, four, ?_⟩
  intro Q qc clique size xq y yq
  by_contra yr
  have ne : x ≠ y := fun e => yr (e ▸ xr)
  have lt : ({x,y} : Finset V).card < Q.card := by rw [card_pair ne]; omega
  obtain ⟨z, zq, diff⟩ := exists_mem_notMem_of_card_lt_card lt
  have xz : x ≠ z := fun e => diff (e ▸ mem_insert_self _ _)
  have yz : y ≠ z := fun e => diff (mem_insert_of_mem (mem_singleton.mpr e.symm))
  exact (out y (qc yq) yr (clique xq yq ne)).no_triangle hx (qc zq)
    (clique xq zq xz) (clique yq zq yz)

theorem Tree.free (tree : Tree G C) : Free G C := by
  intro Q sub five
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < Q.card by rw [five.card_eq]; decide)
  obtain ⟨R, _, four, inside⟩ := tree.clique_inside (sub hx)
  have le := card_le_card (inside Q sub five.isClique (by rw [five.card_eq]; decide) hx)
  rw [four.card_eq, five.card_eq] at le
  omega

theorem Tree.fours (tree : Tree G C) (a : G.IsNClique 4 A) (q : G.IsNClique 4 Q)
    (sub : A ⊆ C) (sub' : Q ⊆ C) (xa : x ∈ A) (xq : x ∈ Q) : A = Q := by
  obtain ⟨R, _, four, inside⟩ := tree.clique_inside (sub xa)
  have eq := eq_of_subset_of_card_le (inside A sub a.isClique (by rw [a.card_eq]; decide) xa)
    (four.card_eq.le.trans a.card_eq.ge)
  exact eq.trans (eq_of_subset_of_card_le
    (inside Q sub' q.isClique (by rw [q.card_eq]; decide) xq)
    (four.card_eq.le.trans q.card_eq.ge)).symm

theorem no_creation (ok : Free G B) (no : ¬ Free G (insert x B)) : born G B x = ∅ := by
  apply eq_empty_of_forall_notMem
  intro C hc
  obtain ⟨Q, sub, five, xq⟩ := activation ok no
  obtain ⟨_, tree, closed⟩ := mem_counted.mp (mem_sdiff.mp hc).1
  exact tree.free Q (clique_closed closed sub five.isClique xq (born_mem hc)) five

variable [Fintype V] [DecidableRel G.Adj]

theorem Primary.activation_gain (h : Primary G B H) (hx : Hole B H x)
    (no : ¬ Free G (insert x B)) :
    cost G (insert x B) + (lost G B x).card = cost G B + degIn G B x := by
  have eq := balance G B x
  rw [no_creation h.left no, card_empty] at eq
  unfold cost
  rw [edges_insert hx.1]
  omega

theorem Primary.release_compare (h : Primary G B H) (hx : Hole B H x)
    (hy : y ∈ insert x B) (ok : Free G ((insert x B).erase y)) :
    cost G B ≤ cost G ((insert x B).erase y) ∧
    (cost G ((insert x B).erase y) ≤ cost G B → Primary G ((insert x B).erase y) H) := by
  have disj := (disjoint_insert_left.mpr ⟨hx.2, h.disj⟩).mono_left (erase_subset y _)
  have v : Valid G ((insert x B).erase y) H := ⟨disj, ok, h.right⟩
  have before := holes_eq h.disj
  have after := holes_eq disj
  have size := card_erase_add_one hy
  rw [card_insert_of_notMem hx.1] at size
  constructor
  · have le := h.optimal _ _ v
    unfold total at le
    omega
  intro le
  apply h.move v
  unfold total
  omega

/-- At a feasible release costing at least five, both the hole and the
released vertex attain equality and the latter has degree five in L. -/
theorem Primary.five_release (h : Primary G B H) (hx : Hole B H x)
    (bound : ∀ v, G.degree v ≤ 9) (no : ¬ Free G (insert x B))
    (hy : y ∈ insert x B) (ok : Free G ((insert x B).erase y))
    (gain : cost G ((insert x B).erase y) + 5 ≤ cost G (insert x B)) :
    Primary G ((insert x B).erase y) H ∧
      cost G (insert x B) = cost G B + 5 ∧
      cost G (insert x B) = cost G ((insert x B).erase y) + 5 ∧
      degIn G (insert x B) y = 5 ∧ G.IsNClique 4 (anchors G H y) := by
  obtain ⟨cmp, keep⟩ := h.release_compare hx hy ok
  have eq := h.activation_gain hx no
  have upper := h.hole_upper (bound _) hx
  have next := keep (by omega)
  have hole : Hole ((insert x B).erase y) H y :=
    ⟨notMem_erase _ _, disjoint_left.mp (disjoint_insert_left.mpr ⟨hx.2, h.disj⟩) hy⟩
  have back : ¬ Free G (insert y ((insert x B).erase y)) := by rwa [insert_erase hy]
  have g := next.activation_gain hole back
  rw [insert_erase hy] at g
  have cap := next.hole_upper (bound _) hole
  have rn := next.flip.hole_lower hole.flip
  have sum := degIn_le_degree (G := G) ((insert x B).erase y ∪ H) y
  rw [degIn_union next.disj] at sum
  have le := bound y
  have equal : anchors G ((insert x B).erase y) y = anchors G (insert x B) y := by
    ext u
    simp only [mem_anchors, mem_erase]
    exact ⟨fun a => ⟨a.1.2, a.2⟩, fun a => ⟨⟨a.2.ne.symm, a.1⟩, a.2⟩⟩
  have five : degIn G ((insert x B).erase y) y = 5 := by omega
  refine ⟨next, by omega, by omega, ?_, next.flip.hole_four le hole.flip (by omega)⟩
  unfold degIn at five ⊢
  rwa [equal] at five

end BK9.V3.Partition
