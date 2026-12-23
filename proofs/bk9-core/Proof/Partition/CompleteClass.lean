import Partition.NoBrokenHigh

/-! # A353 v2 VI §4. The complete classes used for later exchanges -/

namespace BK9.V3.Partition
open Finset BK9.F.Parts

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {x y : V} {X Y : Finset V} {p q : Position V}

structure CompleteClass (G : SimpleGraph V) (X : Finset V) : Prop where
  piece : Piece G X
  full : G.IsNClique 7 X ∨ G.IsNClique 8 X

omit [DecidableRel G.Adj] in
theorem CompleteClass.large (c : CompleteClass G X) (hit : x ∈ X) : Large G x := by
  rcases c.full with seven | eight
  · exact ⟨X,seven,hit⟩
  obtain ⟨K,mem,sub,size⟩ := exists_subsuperset_card_eq
    (singleton_subset_iff.mpr hit) (show ({x} : Finset V).card ≤ 7 by simp)
    (by rw [eight.card_eq]; decide)
  exact ⟨K,⟨fun _ i _ j => eight.isClique (sub i) (sub j),size⟩,singleton_subset_iff.mp mem⟩

omit [DecidableRel G.Adj] in
theorem CompleteClass.clique (c : CompleteClass G X) : G.IsClique (X : Set V) :=
  c.full.elim (fun h => h.isClique) (fun h => h.isClique)

theorem CompleteClass.not_tip (c : CompleteClass G X) (m : Reverse.Minimum G)
    (hit : x ∈ X) : ¬ MissingTip G x := by
  rintro ⟨K,y,size,d⟩
  have other : Broken G K x y := ⟨d,size⟩
  have eq := c.piece.same (other.piece m) m (not_disjoint_iff.mpr ⟨x,hit,by simp⟩)
  exact d.nonedge (c.clique hit (by change y ∈ X; rw [eq]; simp) d.ne)

theorem Large.classify (large : Large G x) (m : Reverse.Minimum G) :
    (∃ X, CompleteClass G X ∧ x ∈ X) ∨
      ∃ F a b, Broken G F a b ∧ x ∈ F ∪ {a,b} := by
  obtain ⟨K,seven,xk⟩ := large
  obtain ⟨A,sub,size⟩ := exists_subset_card_eq
    (show 6 ≤ K.card by rw [seven.card_eq]; decide)
  have six : G.IsNClique 6 A := ⟨fun _ i _ j => seven.isClique (sub i) (sub j),size⟩
  have piece : Piece G (part G A) := ⟨A,six,rfl⟩
  obtain ⟨u,ua⟩ := card_pos.mp (show 0 < A.card by omega)
  have inc := seven_inside m piece seven (sub ua) (BK9.F.Parts.self six ua)
  have has : Tips.HasSeven G (part G A) := ⟨K,inc,seven⟩
  have full := ((Tips.classify_sixes m piece).resolve_right (fun h => h.1 has)).2
  rcases full with s | e | ⟨F,a,b,n,d,eq⟩
  · exact .inl ⟨_,⟨piece,.inl s⟩,inc xk⟩
  · exact .inl ⟨_,⟨piece,.inr e⟩,inc xk⟩
  exact .inr ⟨F,a,b,⟨d,n⟩,eq ▸ inc xk⟩

theorem High.complete (high : High G q.H x) (m : Reverse.Minimum G)
    (t : Tied G p q) (large : Large G x) : ∃ X, CompleteClass G X ∧ x ∈ X := by
  rcases large.classify m with h | ⟨F,a,b,d,mem⟩
  · exact h
  exact (d.no_high m t mem high).elim

theorem CompleteClass.opposite (c : CompleteClass G X) (m : Reverse.Minimum G)
    (t : Tied G p q) (xx : x ∈ X) (own : x ∈ q.H)
    (saves : cost G q.H = cost G (q.H.erase x) + 5) :
    anchors G q.B x = X ∩ q.B := by
  have h := (t.stable m).primary.flip
  refine Subset.antisymm (subset_inter (h.large_inside m own (c.large xx) saves c.piece xx)
    (filter_subset _ _)) ?_
  intro v hv
  obtain ⟨vx,vb⟩ := mem_inter.mp hv
  exact mem_anchors.mpr ⟨vb,c.clique xx vx (fun e => disjoint_left.mp h.disj own (e.symm ▸ vb))⟩

theorem CompleteClass.exchange (c : CompleteClass G X) (m : Reverse.Minimum G)
    (t : Tied G p q) (xx : x ∈ X) (own : x ∈ q.H)
    (saves : cost G q.H = cost G (q.H.erase x) + 5) (hit : y ∈ anchors G q.B x) :
    Tied G p (q.largeSwap x y) := by
  have mem := hit
  rw [c.opposite m t xx own saves] at mem
  exact t.large m own (c.large xx) saves hit (c.not_tip m xx) (c.not_tip m (mem_inter.mp mem).1)

end BK9.V3.Partition
