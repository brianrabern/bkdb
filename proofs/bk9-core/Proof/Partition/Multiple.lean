import Partition.Activation

/-! # A353 v2 IV §2. Multiple fives at a hole -/

namespace BK9.V3.Partition

open Finset

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {A B C L H Q P : Finset V} {x y : V}

theorem five_mem (free : Free G B) (sub : Q ⊆ insert x B)
    (five : G.IsNClique 5 Q) : x ∈ Q := by
  by_contra miss
  exact free Q (fun y hy => (mem_insert.mp (sub hy)).resolve_left
    (fun e => miss (e ▸ hy))) five

theorem multiple_far (qsub : Q ⊆ L) (psub : P ⊆ L)
    (q : G.IsNClique 5 Q) (p : G.IsNClique 5 P) (ne : Q ≠ P)
    (four : (Q ∩ P).card = 4) (hy : y ∈ Q ∩ P)
    (hc : C ∈ counted G (L.erase y)) : Disjoint C ((Q ∪ P).erase y) := by
  obtain ⟨_, tree, closed⟩ := mem_counted.mp hc
  have q4 := q.erase_of_mem (mem_inter.mp hy).1
  have p4 := p.erase_of_mem (mem_inter.mp hy).2
  have size := card_erase_add_one hy
  obtain ⟨v, hv⟩ := card_pos.mp
    (show 0 < ((Q ∩ P).erase y).card by omega)
  have vq : v ∈ Q.erase y := erase_subset_erase _ inter_subset_left hv
  have vp : v ∈ P.erase y := erase_subset_erase _ inter_subset_right hv
  by_contra hit
  obtain ⟨u, uc, hu⟩ := not_disjoint_iff.mp hit
  have vc : v ∈ C := by
    rw [erase_union_distrib] at hu
    rcases mem_union.mp hu with hq | hp
    · exact clique_closed closed (erase_subset_erase _ qsub) q4.isClique hq uc vq
    exact clique_closed closed (erase_subset_erase _ psub) p4.isClique hp uc vp
  have eq := tree.fours q4 p4
    (clique_closed closed (erase_subset_erase _ qsub) q4.isClique vq vc)
    (clique_closed closed (erase_subset_erase _ psub) p4.isClique vp vc) vq vp
  apply ne
  rw [← insert_erase (mem_inter.mp hy).1, eq, insert_erase (mem_inter.mp hy).2]

variable [DecidableRel G.Adj]

theorem five_support (free : Free G B) (sub : Q ⊆ insert x B)
    (five : G.IsNClique 5 Q) : Q ⊆ insert x (anchors G B x) := by
  intro y hy
  by_cases eq : y = x
  · exact mem_insert.mpr (Or.inl eq)
  exact mem_insert_of_mem (mem_anchors.mpr ⟨(mem_insert.mp (sub hy)).resolve_left eq,
    five.isClique (five_mem free sub five) hy (Ne.symm eq)⟩)

/-- The two fives occupy the six consisting of the hole and all five
contacts. Every further five must lie in this same six. -/
theorem multiple_six (free : Free G B) (degree : degIn G B x ≤ 5)
    (qsub : Q ⊆ insert x B) (psub : P ⊆ insert x B)
    (q : G.IsNClique 5 Q) (p : G.IsNClique 5 P) (ne : Q ≠ P) :
    (Q ∩ P).card = 4 ∧ (Q ∪ P).card = 6 ∧ Q ∪ P = insert x (anchors G B x) := by
  have lt : (Q ∩ P).card < 5 := by
    by_contra h
    have a := eq_of_subset_of_card_le (s := Q ∩ P) (t := Q)
      inter_subset_left (by rw [q.card_eq]; omega)
    have b := eq_of_subset_of_card_le (s := Q ∩ P) (t := P)
      inter_subset_right (by rw [p.card_eq]; omega)
    exact ne (a.symm.trans b)
  have sub := union_subset (five_support free qsub q) (five_support free psub p)
  have bound := card_le_card sub
  have high := card_insert_le x (anchors G B x)
  have eq := card_union_add_card_inter Q P
  rw [q.card_eq, p.card_eq] at eq
  unfold degIn at degree
  exact ⟨by omega, by omega, eq_of_subset_of_card_le sub (by omega)⟩

omit [DecidableRel G.Adj] in
theorem multiple_contacts (q : G.IsNClique 5 Q) (p : G.IsNClique 5 P)
    (hy : y ∈ Q ∩ P) :
    ∀ v ∈ (Q ∪ P).erase y, G.Adj y v := by
  intro v hv
  obtain ⟨vy, mem⟩ := mem_erase.mp hv
  rcases mem_union.mp mem with hq | hp
  · exact q.isClique (mem_inter.mp hy).1 hq vy.symm
  exact p.isClique (mem_inter.mp hy).2 hp vy.symm

/-- Exactly the four common rows may be deleted. -/
theorem multiple_release_iff (free : Free G B) (degree : degIn G B x ≤ 5)
    (qsub : Q ⊆ insert x B) (psub : P ⊆ insert x B)
    (q : G.IsNClique 5 Q) (p : G.IsNClique 5 P) (ne : Q ≠ P) :
    Free G ((insert x B).erase y) ↔ y ∈ Q ∩ P := by
  constructor
  · intro ok
    exact mem_inter.mpr ⟨by
      by_contra miss
      exact ok Q (fun _ hv => mem_erase.mpr ⟨fun e => miss (e ▸ hv), qsub hv⟩) q, by
      by_contra miss
      exact ok P (fun _ hv => mem_erase.mpr ⟨fun e => miss (e ▸ hv), psub hv⟩) p⟩
  intro hy K sub five
  obtain ⟨_, six, cover⟩ := multiple_six free degree qsub psub q p ne
  have ymem := mem_union_left P (mem_inter.mp hy).1
  have xmem := mem_union_left P (five_mem free qsub q)
  have inc : K ⊆ Q ∪ P := by
    rw [cover]
    exact five_support free (sub.trans (erase_subset _ _)) five
  have eq : K = (Q ∪ P).erase y := eq_of_subset_of_card_le
    (fun _ hv => mem_erase.mpr ⟨(mem_erase.mp (sub hv)).1, inc hv⟩)
    (by rw [card_erase_of_mem ymem, six, five.card_eq])
  rw [eq] at five
  have clique : G.IsClique (↑(Q ∪ P) : Set V) := by
    intro v hv w hw ne'
    by_cases a : v = y
    · subst v; exact multiple_contacts q p hy w (mem_erase.mpr ⟨ne'.symm, hw⟩)
    by_cases b : w = y
    · subst w; exact (multiple_contacts q p hy v (mem_erase.mpr ⟨ne', hv⟩)).symm
    exact five.isClique (mem_erase.mpr ⟨a,hv⟩) (mem_erase.mpr ⟨b,hw⟩) ne'
  have whole : G.IsNClique 6 (Q ∪ P) := ⟨clique, six⟩
  apply free _ _ (whole.erase_of_mem xmem)
  intro u hu
  exact (mem_insert.mp ((union_subset qsub psub) (mem_erase.mp hu).2)).resolve_left
    (mem_erase.mp hu).1

variable [Fintype V]

theorem Primary.multiple_exchange (h : Primary G B H) (hx : Hole B H x)
    (bound : ∀ v, G.degree v ≤ 9)
    (qsub : Q ⊆ insert x B) (psub : P ⊆ insert x B)
    (q : G.IsNClique 5 Q) (p : G.IsNClique 5 P) (ne : Q ≠ P)
    (hy : y ∈ Q ∩ P) :
    Primary G ((insert x B).erase y) H ∧
      cost G (insert x B) = cost G B + 5 ∧
      cost G (insert x B) = cost G ((insert x B).erase y) + 5 ∧
      degIn G (insert x B) y = 5 ∧ G.IsNClique 4 (anchors G H y) := by
  have bound' := h.hole_upper (bound _) hx
  have ok := (multiple_release_iff h.left bound' qsub psub q p ne).mpr hy
  have mem := qsub (mem_inter.mp hy).1
  apply h.five_release hx bound (fun free => free Q qsub q) mem ok
  obtain ⟨four, six, _⟩ := multiple_six h.left bound' qsub psub q p ne
  have g := uncounted_gain (notMem_erase y (insert x B))
    (erase_subset_erase y (union_subset qsub psub))
    (fun _ => multiple_far qsub psub q p ne four hy)
  rw [insert_erase mem] at g
  have size : ((Q ∪ P).erase y).card = 5 := by
    rw [card_erase_of_mem (mem_union_left _ (mem_inter.mp hy).1), six]
  have sub : (Q ∪ P).erase y ⊆ anchors G ((Q ∪ P).erase y) y :=
    fun v hv => mem_anchors.mpr ⟨hv, multiple_contacts q p hy v hv⟩
  exact le_trans (Nat.add_le_add_left (size.ge.trans (card_le_card sub)) _) g

end BK9.V3.Partition
