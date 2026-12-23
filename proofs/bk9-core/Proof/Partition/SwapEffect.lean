import Partition.Departure

/-! # A353 v2 VI §§3–4. Graph consequences shared by the three kinds of swaps -/

namespace BK9.V3.Partition
open Finset

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {i x y : V} {p q : Position V} {H B R : Finset V}

/-- For every swap the initiating graph keeps the very same counted
components. The opposite graph has a pointwise substitution isomorphism. -/
structure SwapEffect (G : SimpleGraph V) [DecidableRel G.Adj]
    (H B : Finset V) (x y : V) : Prop where
  own : x ∈ H
  hit : y ∈ anchors G B x
  saves : cost G H = cost G (H.erase x) + 5
  primary : Primary G (insert y (H.erase x)) ((insert x B).erase y)
  first : cost G (insert y (H.erase x)) = cost G H
  second : cost G ((insert x B).erase y) = cost G B
  contacts : degIn G (H.erase x) y = 5
  zero : degIn G (B \ anchors G B x) y = 0
  same : counted G (insert y (H.erase x)) = counted G H
  number : (counted G ((insert x B).erase y)).card = (counted G B).card
  iso : Nonempty (SimpleGraph.Iso (G.induce (B : Set V))
    (G.induce (↑((insert x B).erase y) : Set V)))

theorem Primary.swap_effect (h : Primary G H B) (m : Reverse.Minimum G)
    (own : x ∈ H) (saves : cost G H = cost G (H.erase x) + 5) (hit : y ∈ anchors G B x)
    (free : Free G (insert y (H.erase x))) : SwapEffect G H B x y := by
  have base := (h.omit_vertex own saves).flip
  have hole : Hole B (H.erase x) x := ⟨disjoint_left.mp h.disj own,notMem_erase _ _⟩
  obtain ⟨_,four,same⟩ := h.opposite (m.degree_le _) own saves
  obtain ⟨Q,u,small⟩ := base.four_ordinary hole (m.degree_le _) four.card_eq
  have five := four.insert fun _ hv => (mem_anchors.mp hv).2
  have key := u.only _ (insert_subset_insert x (filter_subset _ _)) five
  subst Q
  obtain ⟨second,mid⟩ := base.ordinary_exchange hole u small (mem_insert_of_mem hit)
  have vac : Hole (H.erase x) ((insert x B).erase y) y :=
    ⟨fun e => disjoint_right.mp h.disj (mem_anchors.mp hit).1 (mem_erase.mp e).2,notMem_erase _ _⟩
  obtain ⟨contacts,gain,same',_⟩ := mid.flip.feasible (m.degree_le _) vac free
  have zero : degIn G (B \ anchors G B x) y = 0 := by
    have eq := ((base.four_exits m.degree_le hole four.card_eq).2 y hit).2
    have upper := (degIn_le_degree (G := G) ((insert x B).erase y ∪ H.erase x) y).trans (m.degree_le _)
    rw [degIn_union mid.disj] at upper
    omega
  obtain ⟨iso,edge⟩ := no_exit_iso hole.1 four hit zero
  refine ⟨own,hit,saves,mid.flip.fill vac free gain.le,gain.trans saves.symm,second,
    contacts,zero,same'.trans same.symm,?_,iso⟩
  unfold cost at second
  rw [edge] at second
  exact Nat.add_left_cancel second

theorem Protected.effect (a : Protected G q i x R) (m : Reverse.Minimum G)
    (g : Good G q) (hit : Completes G R y) : SwapEffect G q.B q.H x y :=
  g.primary.swap_effect m a.high.mem (a.high.saves m g.primary) (a.opposite g hit)
    (a.swap m g hit).primary.left

theorem Primary.large_effect (h : Primary G H B) (m : Reverse.Minimum G)
    (own : x ∈ H) (large : Large G x) (saves : cost G H = cost G (H.erase x) + 5)
    (hit : y ∈ anchors G B x) : SwapEffect G H B x y :=
  h.swap_effect m own saves hit
    (large_free m h.toValid large (h.opposite (m.degree_le _) own saves).2.1 hit)

end BK9.V3.Partition
