import Partition.Terminal

/-! # A353 v2 V §1. The ordinary activation forced by an exit -/

namespace BK9.V3.Partition

open Finset

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {B H R : Finset V} {x p : V}

def Filled (B H : Finset V) : Prop := ∀ v, v ∈ B ∨ v ∈ H

/-- The four on the original side after x is omitted. Its contacts with
the rest of the side have excess at most one. Each row has at most one exit. -/
structure ExitData (G : SimpleGraph V) [DecidableRel G.Adj] (H R : Finset V) : Prop where
  sub : R ⊆ H
  four : G.IsNClique 4 R
  bound : excess G (H \ R) R ≤ 1
  exits : ∀ u ∈ R, degIn G (H \ R) u ≤ 1

theorem Primary.four_exits (h : Primary G B H) (bound : ∀ v, G.degree v ≤ 9)
    (hx : Hole B H x) (degree : degIn G B x = 4) :
    ExitData G B (anchors G B x) ∧
    ∀ z ∈ anchors G B x, Primary G ((insert x B).erase z) H ∧
      degIn G ((insert x B).erase z) z = 4 + degIn G (B \ anchors G B x) z := by
  have four := h.hole_four (bound x) hx degree
  obtain ⟨Q,u,small⟩ := h.four_ordinary hx (bound _) degree
  have five := four.insert (fun _ hv => (mem_anchors.mp hv).2)
  have rsub : anchors G B x ⊆ B := filter_subset _ _
  have eq := u.only _ (insert_subset_insert x rsub) five
  subst Q
  have rest : insert x B \ insert x (anchors G B x) = B \ anchors G B x := by
    ext v
    simp only [mem_sdiff, mem_insert]
    have ne : v ∈ B → v ≠ x := fun hv e => hx.1 (e ▸ hv)
    grind
  have excessBound := h.ordinary_excess hx u small
  rw [rest] at excessBound
  have row (z : V) (hz : z ∈ anchors G B x) :
      Primary G ((insert x B).erase z) H ∧
      degIn G ((insert x B).erase z) z = 4 + degIn G (B \ anchors G B x) z := by
    have zq : z ∈ insert x (anchors G B x) := mem_insert_of_mem hz
    obtain ⟨_,next⟩ := h.ordinary_exchange hx u small zq
    refine ⟨next, ?_⟩
    have pieces : (insert x B).erase z =
        (insert x (anchors G B x)).erase z ∪ (B \ anchors G B x) := by
      ext v
      simp only [mem_erase, mem_insert, mem_union, mem_sdiff]
      have sub : v ∈ anchors G B x → v ∈ B := fun hv => rsub hv
      grind
    have d : Disjoint (insert x (anchors G B x)) (B \ anchors G B x) :=
      disjoint_insert_left.mpr ⟨fun hm => hx.1 (mem_sdiff.mp hm).1, disjoint_sdiff⟩
    rw [pieces, degIn_union (d.mono_left (erase_subset _ _)), clique_deg five zq]
  refine ⟨⟨rsub, four, (link_charge_mono G _ (subset_insert _ _)).trans excessBound, ?_⟩, row⟩
  intro z hz
  obtain ⟨next, side⟩ := row z hz
  have hole : Hole ((insert x B).erase z) H z :=
    ⟨notMem_erase _ _, disjoint_left.mp h.disj (rsub hz)⟩
  have cap := next.hole_upper (bound _) hole
  omega

/-- The presence of a B exit forces the comparison. No permission
hypothesis or actual transition is needed. -/
theorem Primary.exit_data (h : Primary G H B) (bound : ∀ v, G.degree v ≤ 9)
    (old : x ∈ H) (eq : cost G H = cost G (H.erase x) + 5)
    (mem : p ∈ anchors G B x) (exit : 0 < degIn G (B \ anchors G B x) p) :
    degIn G (B \ anchors G B x) p = 1 ∧
      degIn G (H.erase x) p = 4 ∧ ExitData G (H.erase x) (anchors G (H.erase x) p) := by
  have opp := (h.opposite (bound x) old eq).2.1
  have base := (h.omit_vertex old eq).flip
  have hole : Hole B (H.erase x) x :=
    ⟨disjoint_left.mp h.disj old,notMem_erase _ _⟩
  obtain ⟨data, row⟩ := base.four_exits bound hole opp.card_eq
  have one := data.exits p mem
  obtain ⟨next, side⟩ := row p mem
  have fresh : Hole ((insert x B).erase p) (H.erase x) p :=
    ⟨notMem_erase _ _, disjoint_left.mp base.disj (mem_anchors.mp mem).1⟩
  have sum := degIn_le_degree (G := G) ((insert x B).erase p ∪ H.erase x) p
  rw [degIn_union next.disj] at sum
  have lower := next.flip.hole_lower fresh.flip
  have high := bound p
  have four : degIn G (H.erase x) p = 4 := by omega
  exact ⟨by omega, four, (next.flip.four_exits bound fresh.flip four).1⟩

end BK9.V3.Partition
