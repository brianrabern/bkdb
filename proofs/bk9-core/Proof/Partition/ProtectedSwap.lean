import Partition.ProtectedFree

/-! # A353 v2 V §2. Protected swap with isomorphism on the opposite side -/

namespace BK9.V3.Partition
open Finset

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
  {B H P R : Finset V} {x w z : V}

/-- Replace one vertex by another having exactly the same contacts with
the remaining vertices. The isomorphism fixes those vertices pointwise. -/
def exchangeIso (out : x ∉ B) (mem : w ∈ B)
    (eq : ∀ v ∈ B.erase w, G.Adj x v ↔ G.Adj w v) :
    SimpleGraph.Iso (G.induce (B : Set V)) (G.induce (↑((insert x B).erase w) : Set V)) := by
  have ne : x ≠ w := fun e => out (e.symm ▸ mem)
  have bij (v : V) : v ∈ (B : Set V) ↔ Equiv.swap w x v ∈ (↑((insert x B).erase w) : Set V) := by
    by_cases vw : v = w
    · subst v; simp [ne,mem]
    by_cases vx : v = x
    · subst v; simp [out]
    simp [Equiv.swap_apply_of_ne_of_ne vw vx, vw, vx]
  refine ⟨Equiv.subtypeEquiv (Equiv.swap w x) bij, ?_⟩
  intro u v
  change G.Adj (Equiv.swap w x u.val) (Equiv.swap w x v.val) ↔ G.Adj u.val v.val
  have ux : u.val ≠ x := fun e => out (e ▸ (show u.val ∈ B from u.property))
  have vx : v.val ≠ x := fun e => out (e ▸ (show v.val ∈ B from v.property))
  by_cases uw : u.val = w
  · rw [uw, Equiv.swap_apply_left]
    by_cases vw : v.val = w
    · simp [vw]
    rw [Equiv.swap_apply_of_ne_of_ne vw vx]
    exact eq _ (mem_erase.mpr ⟨vw,v.property⟩)
  rw [Equiv.swap_apply_of_ne_of_ne uw ux]
  by_cases vw : v.val = w
  · rw [vw, Equiv.swap_apply_left]
    exact ⟨fun e => ((eq _ (mem_erase.mpr ⟨uw,u.property⟩)).mp e.symm).symm,
      fun e => ((eq _ (mem_erase.mpr ⟨uw,u.property⟩)).mpr e.symm).symm⟩
  rw [Equiv.swap_apply_of_ne_of_ne vw vx]

variable [DecidableRel G.Adj]

theorem no_exit_iso (out : x ∉ B)
    (p : G.IsNClique 4 (anchors G B x)) (wp : w ∈ anchors G B x)
    (zero : degIn G (B \ anchors G B x) w = 0) :
    Nonempty (SimpleGraph.Iso (G.induce (B : Set V))
      (G.induce (↑((insert x B).erase w) : Set V))) ∧
    edges G ((insert x B).erase w) = edges G B := by
  obtain ⟨wb,adj⟩ := mem_anchors.mp wp
  have eq (v : V) (hv : v ∈ B.erase w) : G.Adj x v ↔ G.Adj w v := by
    obtain ⟨ne,vb⟩ := mem_erase.mp hv
    refine ⟨fun e => p.isClique wp (mem_anchors.mpr ⟨vb,e⟩) ne.symm, ?_⟩
    intro e
    by_contra miss
    have mem : v ∈ anchors G (B \ anchors G B x) w :=
      mem_anchors.mpr ⟨mem_sdiff.mpr ⟨vb,fun hit => miss (mem_anchors.mp hit).2⟩,e⟩
    exact Nat.ne_of_gt (card_pos.mpr ⟨v,mem⟩) zero
  refine ⟨⟨exchangeIso out wb eq⟩, ?_⟩
  have key : anchors G (B.erase w) x = anchors G (B.erase w) w := by
    ext v
    rw [mem_anchors, mem_anchors]
    exact and_congr_right (eq v)
  have old := edges_insert (G := G) (notMem_erase w B)
  rw [insert_erase wb] at old
  rw [erase_insert_of_ne adj.ne, edges_insert (fun hv => out (mem_erase.mp hv).2), old,
    degIn, degIn, key]

variable [Fintype V] {J : SimpleGraph V} [DecidableRel J.Adj] {W : Finset V}

/-- All graph conclusions of the exchange before changing the label records. -/
structure Swapped (G : SimpleGraph V) [DecidableRel G.Adj] (H B R : Finset V) (x w : V) :
    Prop where
  primary : Primary G (insert w (H.erase x)) ((insert x B).erase w)
  first : cost G (insert w (H.erase x)) = cost G H
  second : cost G ((insert x B).erase w) = cost G B
  contacts : degIn G (H.erase x) w = 5
  same : counted G (insert w (H.erase x)) = counted G H
  number : (counted G ((insert x B).erase w)).card = (counted G B).card
  iso : Nonempty (SimpleGraph.Iso (G.induce (B : Set V))
    (G.induce (↑((insert x B).erase w) : Set V)))
  permit : Permitted G (insert w R) x
  reverse : Permitted G (insert x (anchors G B x)) w

theorem Witness.protected_swap (crit : Witness G H J W) (h : Primary G H B)
    (fill : Filled H B) (m : Reverse.Minimum G) (hx : x ∈ W) (high : 5 ≤ degIn J W x)
    (label : Recorded G H R z) (xr : x ∈ R) (wr : Completes G R w) :
    Swapped G H B R x w := by
  have eq := (crit.saturated h (m.degree_le _) hx high).1
  obtain ⟨_,p,same⟩ := h.opposite (m.degree_le _) (crit.sub hx) eq
  obtain ⟨wp,none⟩ := crit.protected_exit h fill m hx high label.sub label.four xr wr
  have ps : anchors G B x ⊆ B := filter_subset _ _
  have dis := h.disj.mono label.sub ps
  have xp : Completes G (anchors G B x) x := fun _ hv => (mem_anchors.mp hv).2
  have out := disjoint_left.mp h.disj (crit.sub hx)
  have hole : Hole B (H.erase x) x := ⟨out, notMem_erase _ _⟩
  have old := (h.omit_vertex (crit.sub hx) eq).flip
  obtain ⟨Q,u,small⟩ := old.four_ordinary hole (m.degree_le _) p.card_eq
  have key := u.only _ (insert_subset_insert x ps) (p.insert xp)
  subst Q
  obtain ⟨second,mid⟩ := old.ordinary_exchange hole u small (mem_insert_of_mem wp)
  have vac : Hole (H.erase x) ((insert x B).erase w) w :=
    ⟨fun e => disjoint_right.mp h.disj (ps wp) (mem_erase.mp e).2,notMem_erase _ _⟩
  have ok := crit.protected_free h fill m hx high label xr wr
  obtain ⟨contacts,gain,same',_⟩ := mid.flip.feasible (m.degree_le _) vac ok
  obtain ⟨iso,edge⟩ := no_exit_iso out p wp none
  refine ⟨mid.flip.fill vac ok gain.le, gain.trans eq.symm, second, contacts,
    same'.trans same.symm, ?_, iso, mutual_permission m dis label.four p xr wp xp wr,
    mutual_permission m dis.symm p label.four wp xr wr xp⟩
  unfold cost at second
  rw [edge] at second
  exact Nat.add_left_cancel second

end BK9.V3.Partition
