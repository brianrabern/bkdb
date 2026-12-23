import FourCut
import FoldCritical

/-! # Contracting the monochromatic shore of a four-edge cut -/

namespace BK9.V3
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S A B : Finset V} {z v : V}

/-- Keep the B shore, folding the A shore into a boundary vertex z. -/
structure MonoCut (G : SimpleGraph V) [DecidableRel G.Adj] (S A B : Finset V) (z : V) :
    Prop where
  cov : S = A ∪ B
  dis : Disjoint A B
  four : crossing G A B = 4
  mono : MonoEnds G A B
  hz : z ∈ A
  touch : ∃ v ∈ B, G.Adj z v

theorem MonoEnds.choose (mono : MonoEnds G A B) (four : crossing G A B = 4)
    (cov : S = A ∪ B) (dis : Disjoint A B) : ∃ z, MonoCut G S A B z := by
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < (cutEdges G A B).card by
    rw [card_cutEdges, four]; decide)
  obtain ⟨ha,hb,g⟩ := mem_cutEdges.mp he
  exact ⟨_,cov,dis,four,mono,ha,_,hb,g⟩

namespace MonoCut
variable (p : MonoCut G S A B z)
include p

theorem out : z ∉ B := disjoint_left.mp p.dis p.hz
theorem left : A ⊆ S := p.cov.symm ▸ subset_union_left
theorem right : B ⊆ S := p.cov.symm ▸ subset_union_right
theorem rest : S \ B = A := by rw [p.cov, union_sdiff_cancel_right p.dis]
theorem link (hv : v ∈ B) : (foldGraph G S B z).Adj z v ↔ ∃ u ∈ A, G.Adj u v := by
  rw [foldGraph.boundary p.right p.out hv, p.rest]

theorem rainbow (h : CriticalOn G S) : RainbowEnds G B A :=
  h.rainbow_of_mono (p.cov.trans (union_comm ..))
    ((crossing_comm ..).trans p.four) p.dis.symm
    (by obtain ⟨v,hv,_⟩ := p.touch; exact ⟨v,hv⟩) p.mono

theorem endpoints (h : CriticalOn G S) :
    Set.InjOn (fun e : V × V => e.2) ↑(cutEdges G A B) := by
  obtain ⟨c, hc⟩ := h.colour_shore (p.cov.trans (union_comm ..)) p.dis.symm ⟨z,p.hz⟩
  intro e he f hf eq
  have same : e.swap = f.swap :=
    p.rainbow h c hc (cutEdges_swap he) (cutEdges_swap hf) (congrArg c eq)
  exact Prod.swap_injective same

theorem one (h : CriticalOn G S) (hv : v ∈ B) : degIn G A v ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨ha,e⟩ := mem_anchors.mp ha
  obtain ⟨hb,f⟩ := mem_anchors.mp hb
  have eq : (a,v) = (b,v) := p.endpoints h
    (mem_cutEdges.mpr ⟨ha,hv,e.symm⟩) (mem_cutEdges.mpr ⟨hb,hv,f.symm⟩) rfl
  exact congrArg Prod.fst eq

theorem critical (h : CriticalOn G S) :
    CriticalOn (foldGraph G S B z) (insert z B) := by
  apply foldGraph.critical p.right p.out h (p.left p.hz) p.touch
  · rintro ⟨c, bound, valid⟩
    have hc : FourOn G B c :=
      ⟨fun _ hu => bound _ (mem_insert_of_mem hu),
       fun _ hu _ hv e => valid _ (mem_insert_of_mem hu) _ (mem_insert_of_mem hv)
        ((foldGraph.interior p.right p.out hu hv).mpr e)⟩
    let f (e : V × V) := c e.1
    have sub : (cutEdges G B A).image f ⊆ range 4 :=
      image_subset_iff.mpr fun e he => mem_range.mpr (hc.bound _ (mem_cutEdges.mp he).1)
    have all : (cutEdges G B A).image f = range 4 := by
      apply eq_of_subset_of_card_le sub
      rw [card_image_of_injOn (p.rainbow h c hc), card_cutEdges, crossing_comm, p.four, card_range]
    have found := mem_range.mpr (bound _ (mem_insert_self ..))
    rw [← all] at found
    obtain ⟨e, he, eq⟩ := mem_image.mp found
    obtain ⟨hb,ha,g⟩ := mem_cutEdges.mp he
    exact valid _ (mem_insert_self ..) _ (mem_insert_of_mem hb)
      ((p.link hb).mpr ⟨_,ha,g.symm⟩) eq.symm
  · intro a _ b _ _ diff c hc u hu v hv e
    rw [p.rest] at hu
    have colour : FourOn G A c := by
      apply hc.restrict p.left
      intro i hi j hj g
      refine deleteEdges_adj.mpr ⟨g, ?_⟩
      intro eq
      have same : foldTo B z i = foldTo B z j :=
        (foldTo.outside (disjoint_left.mp p.dis hi)).trans
          (foldTo.outside (disjoint_left.mp p.dis hj)).symm
      rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp eq) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact diff same
      · exact diff same.symm
    obtain ⟨w, hw, zw⟩ := p.touch
    exact p.mono c colour (u,v) (mem_cutEdges.mpr ⟨hu,hv,e⟩) (z,w)
      (mem_cutEdges.mpr ⟨p.hz,hw,zw⟩)

variable [DecidableRel (foldGraph G S B z).Adj]

theorem degree (h : CriticalOn G S) : degIn (foldGraph G S B z) (insert z B) z = 4 := by
  have eq : anchors (foldGraph G S B z) (insert z B) z =
      (cutEdges G A B).image Prod.snd := by
    ext v
    rw [mem_anchors, mem_image]
    constructor
    · rintro ⟨hv,e⟩
      have hb := (mem_insert.mp hv).resolve_left e.ne.symm
      obtain ⟨a,ha,f⟩ := (p.link hb).mp e
      exact ⟨(a,v),mem_cutEdges.mpr ⟨ha,hb,f⟩,rfl⟩
    · rintro ⟨e,he,rfl⟩
      obtain ⟨ha,hb,f⟩ := mem_cutEdges.mp he
      exact ⟨mem_insert_of_mem hb,(p.link hb).mpr ⟨_,ha,f⟩⟩
  unfold degIn
  rw [eq, card_image_of_injOn (p.endpoints h), card_cutEdges, p.four]

theorem preserved (h : CriticalOn G S) (hv : v ∈ B) :
    degIn (foldGraph G S B z) (insert z B) v = degIn G S v := by
  have same : degIn (foldGraph G S B z) B v = degIn G B v :=
    congrArg card (filter_congr fun _ hw => foldGraph.interior p.right p.out hv hw)
  have link : 0 < degIn G A v ↔ (foldGraph G S B z).Adj v z := by
    rw [degIn_pos_iff, adj_comm, p.link hv]
    exact exists_congr fun _ => and_congr_right fun _ => G.adj_comm ..
  have one := p.one h hv
  have whole : degIn G S v = degIn G A v + degIn G B v := by
    rw [p.cov, degIn_union p.dis]
  have dis : Disjoint ({z} : Finset V) B := disjoint_singleton_left.mpr p.out
  rw [whole, ← singleton_union, degIn_union dis, same]
  congr 1
  by_cases e : (foldGraph G S B z).Adj v z
  · have := link.mpr e
    rw [show degIn G A v = 1 by omega]
    simp [degIn, anchors, filter_singleton, e]
  · have := mt link.mp e
    rw [show degIn G A v = 0 by omega]
    simp [degIn, anchors, filter_singleton, e]

end MonoCut
end BK9.V3
