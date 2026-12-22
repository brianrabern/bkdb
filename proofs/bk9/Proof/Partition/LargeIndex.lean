import Partition.CountedTransport

/-! # A353 v2 VIII §3. A changing node containing a large vertex
belongs to a complete class, even for earlier or later occupants. -/

namespace BK9.V3.Partition
open Finset Relation

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {p q r : Position V} {D I A X K : Finset V}
  {l k : Lift V} {x y u v : V}

theorem Wide.large_node (w : Wide G p q x y r) (m : Reverse.Minimum G)
    (large : Large G x) : ∃ X, CompleteClass G X ∧ x ∈ X := by
  have off := large.off m (w.source.stable m).right
  cases w.use with
  | ordinary d => exact (d.small large).elim
  | large c xx => exact ⟨_,c,xx⟩
  | paired a =>
    obtain ⟨z,lab⟩ := a.labelled
    exact (off _ _ _ lab a.xr).elim
  | two a =>
    obtain ⟨z,lab⟩ := a.active.labelled
    exact (off _ _ _ lab a.active.xr).elim

theorem Wide.large_support (w : Wide G p q x y r) (m : Reverse.Minimum G)
    (hit : u ∈ support G (anchors G q.B x)) (big : Large G u) : Large G x := by
  have f := (w.four m).insert fun _ h => (mem_anchors.mp h).2
  rcases hit with here|full
  · exact big.five m f (mem_insert_of_mem here) (mem_insert_self _ _)
  have largeY := big.five m ((w.four m).insert full) (mem_insert_self _ _)
    (mem_insert_of_mem (w.effect m).hit)
  exact largeY.five m f (mem_insert_of_mem (w.effect m).hit) (mem_insert_self _ _)

theorem CompleteClass.includes_support (c : CompleteClass G X) (m : Reverse.Minimum G)
    (t : Tied G p q) (xx : x ∈ X) (own : x ∈ q.H)
    (saves : cost G q.H = cost G (q.H.erase x) + 5) :
    support G (anchors G q.B x) ⊆ (X : Set V) := by
  have h := (t.stable m).primary.flip
  have sub := h.large_inside m own (c.large xx) saves c.piece xx
  have four := (h.opposite (m.degree_le _) own saves).2.1
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (anchors G q.B x).card by rw [four.card_eq]; decide)
  intro u hu
  rcases hu with mem|full
  · exact sub mem
  exact large_five_inside m c.piece (c.large (sub ha)) (four.insert full)
    (mem_insert_of_mem ha) (sub ha) (mem_insert_self _ _)

theorem Changing.large_support (c : Changing G p D l I) (m : Reverse.Minimum G)
    (g : Stage G p D l) (hit : u ∈ support G (l.rows I)) (big : Large G u) :
    ∃ X, CompleteClass G X ∧ support G (l.rows I) ⊆ (X : Set V) := by
  have f := c.index m g
  obtain ⟨k,path,x,y,r,a,row⟩ := c
  have eq := (g.support_eq m f path).symm
  rw [row] at eq
  rw [eq] at hit ⊢
  have w := a.wide m
  obtain ⟨X,C,xx⟩ := w.large_node m (w.large_support m hit big)
  exact ⟨X,C,C.includes_support m w.source xx (w.effect m).own (w.effect m).saves⟩

theorem Changing.outside_seven (c : Changing G p D l I) (m : Reverse.Minimum G)
    (g : Stage G p D l) (vh : v ∈ l.state.H) (miss : ¬ Completes G (l.rows I) v)
    (hit : u ∈ actualRows G p D l I) (seven : G.IsNClique 7 K) (vk : v ∈ K) : u ∉ K := by
  intro uk
  have f := c.index m g
  have mem := f.support m hit
  obtain ⟨X,C,sub⟩ := c.large_support m g mem ⟨K,seven,uk⟩
  have vx := seven_inside m C.piece seven uk (sub mem) vk
  exact miss fun z hz => C.clique vx (sub (.inl hz)) (fun e =>
    disjoint_right.mp (g.tied.stable m).primary.disj vh (e.symm ▸ f.sub hz))

end BK9.V3.Partition
