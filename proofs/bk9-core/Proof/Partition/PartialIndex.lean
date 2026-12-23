import Partition.LargeIndex

/-! # A353 v2 VIII §3. Incomplete nodes, large vertices and transfer -/

namespace BK9.V3.Partition
open Finset Relation

variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] {p q : Position V} {D I A W : Finset V}
  {l : Lift V} {x y v : V}

/-- Even four external contacts on the two sides already rule out a seven. -/
theorem Stage.four_external (g : Stage G p D l) (m : Reverse.Minimum G)
    (vh : v ∈ l.state.H) (many : 4 ≤ A.card)
    (each : ∀ u ∈ A, G.Adj v u ∧ ∃ I, Changing G p D l I ∧
      u ∈ actualRows G p D l I ∧ ¬ Completes G (l.rows I) v) : ¬ Large G v := by
  rintro ⟨K,seven,vk⟩
  have dis : Disjoint (K.erase v) A := by
    apply disjoint_right.mpr
    intro u hu h
    obtain ⟨_,I,c,row,no⟩ := each _ hu
    exact c.outside_seven m g vh no row seven vk (mem_erase.mp h).2
  have sub : K.erase v ∪ A ⊆ anchors G univ v := by
    apply union_subset
    · intro u hu
      exact mem_anchors.mpr ⟨mem_univ _,seven.isClique vk (mem_erase.mp hu).2
        (mem_erase.mp hu).1.symm⟩
    exact fun u hu => mem_anchors.mpr ⟨mem_univ _,(each u hu).1⟩
  have size : (K.erase v ∪ A).card ≤ degIn G univ v := card_le_card sub
  rw [card_union_of_disjoint dis,card_erase_of_mem vk,seven.card_eq,degIn_univ] at size
  have := m.degree_le v
  omega

theorem Changing.partial_contact (c : Changing G p D l I) (m : Reverse.Minimum G)
    (g : Stage G p D l) (row : x ∈ l.rows I) (e : G.Adj v x)
    (no : ¬ Completes G (l.rows I) v) : PartialContact G l.state.B v x := by
  have f := c.index m g
  refine ⟨f.sub row,e,⟨_,f.sub,f.four,row⟩,?_⟩
  intro Q sub four xq
  rw [← c.nonoverlap m sub four (not_disjoint_iff.mpr ⟨x,row,xq⟩)]
  exact no

variable [DecidableRel J.Adj]

theorem Witness.two_incomplete (w : Witness G (q.H \ D) J W) (m : Reverse.Minimum G)
    (t : Tied G p q) (hv : v ∈ W)
    (a : PartialContact G q.B v x) (b : PartialContact G q.B v y) (diff : x ≠ y) :
    ¬ ∃ Q ⊆ q.B, G.IsNClique 4 Q ∧ Completes G Q v := by
  rintro ⟨Q,sub,four,comp⟩
  have h := (t.stable m).primary
  have z := w.enlarge sdiff_subset
  have lower := z.lower hv
  have upper := degIn_mono (G := G) z.sub v
  have degree := (degIn_le_degree (G := G) (q.B ∪ q.H) v).trans (m.degree_le _)
  rw [degIn_union h.disj] at degree
  exact a.free b diff h.left (by omega) _ (insert_subset (mem_insert_self _ _)
    (sub.trans (subset_insert _ _))) (four.insert comp)

theorem Witness.node_uncounted (w : Witness G (l.state.H \ D) J W) (m : Reverse.Minimum G)
    (g : Stage G p D l) (hv : v ∈ W) (off : Off l.state.right v)
    (a : PartialContact G l.state.B v x) (b : PartialContact G l.state.B v y)
    (diff : x ≠ y) (row : x ∈ l.rows I) : ¬ CountedFour G l.state.B (l.rows I) := by
  rintro ⟨C,hc,sub⟩
  exact (w.enlarge sdiff_subset).transfer m g.tied hv (.inl off) a b diff ⟨C,hc,sub row⟩

end BK9.V3.Partition
