import Partition.HighTransport

/-! # A353 v2 VII §2. The receiving four excludes the other departure -/

namespace BK9.V3.Partition
open Finset

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {p q r s : Position V} {x y u v : V}

namespace Wide

theorem four (a : Wide G p q x u r) (m : Reverse.Minimum G) :
    G.IsNClique 4 (anchors G q.B x) :=
  ((a.source.stable m).primary.flip.opposite (m.degree_le _) (a.effect m).own
    (a.effect m).saves).2.1

theorem five (a : Wide G p q x u r) (m : Reverse.Minimum G) : degIn G q.H x = 5 :=
  ((a.source.stable m).primary.flip.opposite (m.degree_le _) (a.effect m).own (a.effect m).saves).1

theorem cap (a : Wide G p q x u r) (m : Reverse.Minimum G) (hit : v ∈ anchors G q.B x) :
    degIn G q.B v ≤ 4 := by
  have h := (a.source.stable m).primary.flip
  have e := a.effect m
  have base := (h.omit_vertex e.own e.saves).flip
  have data := (base.four_exits m.degree_le
    ⟨disjoint_left.mp h.disj e.own,notMem_erase _ _⟩ (a.four m).card_eq).1
  have split : degIn G q.B v = degIn G (anchors G q.B x) v +
      degIn G (q.B \ anchors G q.B x) v := by
    rw [← degIn_union disjoint_sdiff,union_sdiff_of_subset data.sub]
  rw [split]
  have low := deg_le_erase (G := G) hit
  rw [(a.four m).card_eq] at low
  have := data.exits _ hit
  omega

theorem no_exit (a : Wide G p q x u r) (m : Reverse.Minimum G)
    (vb : v ∈ q.B) (out : v ∉ anchors G q.B x) : ¬ G.Adj u v := by
  intro edge
  have pos : 0 < degIn G (q.B \ anchors G q.B x) u :=
    card_pos.mpr ⟨v,mem_anchors.mpr ⟨mem_sdiff.mpr ⟨vb,out⟩,edge⟩⟩
  exact pos.ne' (a.effect m).zero

theorem avoids (a : Wide G p q x u r) (b : Wide G p.flip q.flip y v s.flip)
    (m : Reverse.Minimum G) : y ∉ anchors G q.B x ∧ y ≠ u ∧ ¬ G.Adj x y ∧ ¬ G.Adj u y := by
  have yb : y ∈ q.B := (b.effect m).own
  have out : y ∉ anchors G q.B x := by
    intro hit
    have cap := a.cap m hit
    have hi : degIn G q.B y = 5 := b.five m
    omega
  exact ⟨out,fun e => out (e.symm ▸ (a.effect m).hit),
    fun adj => out (mem_anchors.mpr ⟨yb,adj⟩),a.no_exit m yb out⟩

theorem unchanged (a : Wide G p q x u r) (b : Wide G p.flip q.flip y v s.flip)
    (m : Reverse.Minimum G) : anchors G r.H y = anchors G q.H y := by
  obtain ⟨_,_,xy,uy⟩ := a.avoids b m
  have yx : ¬ G.Adj y x := fun e => xy e.symm
  have yu : ¬ G.Adj y u := fun e => uy e.symm
  rw [a.right]
  ext w
  simp only [mem_anchors,mem_insert,mem_erase]
  grind

theorem anchors_eq (a : Wide G p q x u r) (b : Wide G p.flip q.flip y v s.flip)
    (m : Reverse.Minimum G) : anchors G q.B x = anchors G s.B x := by
  have a' : Wide G p.flip.flip q.flip.flip x u r.flip.flip := by simpa
  exact (b.unchanged a' m).symm

theorem high (a : Wide G p q x u r) (m : Reverse.Minimum G) (old : High G q.B y)
    (ne : y ≠ u) : High G r.B y := by
  have e := a.effect m
  have out := disjoint_right.mp (a.source.stable m).primary.disj e.own
  have yx : y ≠ x := fun h => out (h ▸ old.mem)
  have same (w : V) (hw : w ∈ q.B) (_wu : w ≠ u) (edge : G.Adj u w) : G.Adj x w := by
    by_contra no
    exact a.no_exit m hw (fun h => no (mem_anchors.mp h).2) edge
  have res : High G r.B (Equiv.swap u x y) := by
    apply old.transport
    · intro w hw
      rw [a.left]
      by_cases hit : w = u
      · rw [hit,Equiv.swap_apply_left]
        exact mem_erase.mpr ⟨(mem_anchors.mp e.hit).2.ne,mem_insert_self _ _⟩
      rw [Equiv.swap_apply_of_ne_of_ne hit (show w ≠ x from fun h => out (h ▸ hw))]
      exact mem_erase.mpr ⟨hit,mem_insert_of_mem hw⟩
    intro z hz w hw edge
    have zx : z ≠ x := fun h => out (h ▸ hz)
    have wx : w ≠ x := fun h => out (h ▸ hw)
    by_cases zu : z = u
    · subst z
      rw [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne edge.ne.symm wx]
      exact same _ hw edge.ne.symm edge
    rw [Equiv.swap_apply_of_ne_of_ne zu zx]
    by_cases wu : w = u
    · subst w
      rw [Equiv.swap_apply_left]
      exact (same _ hz zu edge.symm).symm
    rw [Equiv.swap_apply_of_ne_of_ne wu wx]
    exact edge
  rwa [Equiv.swap_apply_of_ne_of_ne ne yx] at res

end Wide
end BK9.V3.Partition
