import SingleMark

/-! # Transferring triangle exclusions to the ambient graph -/

namespace BK9.V3
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G J : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel J.Adj] {S A L : Finset V} {u v w : V}

namespace CriticalOn
variable (h : CriticalOn G S) (inc : G ≤ J) (cap : ∀ v ∈ S, degIn J S v ≤ 5)
include h inc cap

theorem two_omissions (hu : u ∈ S) (hv : v ∈ S) (hw : w ∈ S) (ne : v ≠ w)
    (uv : J.Adj u v) (uw : J.Adj u w) (nv : ¬ G.Adj u v) (nw : ¬ G.Adj u w) :
    False := by
  have subset : insert v (insert w (anchors G S u)) ⊆ anchors J S u :=
    insert_subset (mem_anchors.mpr ⟨hv,uv⟩) (insert_subset (mem_anchors.mpr ⟨hw,uw⟩)
      (fun _ ha => mem_anchors.mpr ⟨(mem_anchors.mp ha).1,inc (mem_anchors.mp ha).2⟩))
  have bound := (card_le_card subset).trans (cap u hu)
  rw [card_insert_of_notMem (by simp [ne,mem_anchors,nv]),
    card_insert_of_notMem (by simp [mem_anchors,nw])] at bound
  have min : 4 ≤ (anchors G S u).card := h.min_degree hu
  omega

theorem no_triangle_across (sub : A ⊆ S) (left : L.card ≤ 2) (right : (A \ L).card ≤ 2)
    (apart : ∀ u ∈ L, ∀ v ∈ A \ L, ¬ G.Adj u v) :
    ¬ ∃ T ⊆ A, J.IsNClique 3 T := by
  rintro ⟨T,ta,cl⟩
  have small := cl.card_eq
  have toS := ta.trans sub
  have full : CliqueOn J T := cl.isClique
  obtain ⟨u,ut,uo⟩ := exists_mem_notMem_of_card_lt_card (left.trans_lt (by omega : 2 < T.card))
  obtain ⟨v,vt,vo⟩ := exists_mem_notMem_of_card_lt_card (right.trans_lt (by omega : 2 < T.card))
  have ul := mem_sdiff.mpr ⟨ta ut,uo⟩
  have vl : v ∈ L := by
    by_contra no
    exact vo (mem_sdiff.mpr ⟨ta vt,no⟩)
  have uv : u ≠ v := fun eq => uo (eq.symm ▸ vl)
  obtain ⟨w,wt,wo⟩ := exists_mem_notMem_of_card_lt_card
    ((card_pair uv).trans_lt (by omega : 2 < T.card))
  simp only [mem_insert,mem_singleton,not_or] at wo
  have uw : u ≠ w := Ne.symm wo.1
  have vw : v ≠ w := Ne.symm wo.2
  by_cases wl : w ∈ L
  · exact h.two_omissions inc cap (toS ut) (toS vt) (toS wt) vw
      (full _ ut _ vt uv) (full _ ut _ wt uw)
      (fun e => apart _ vl _ ul e.symm) (fun e => apart _ wl _ ul e.symm)
  · exact h.two_omissions inc cap (toS vt) (toS ut) (toS wt) uw
      (full _ vt _ ut uv.symm) (full _ vt _ wt vw)
      (apart _ vl _ ul) (apart _ vl _ (mem_sdiff.mpr ⟨ta wt,wl⟩))

end CriticalOn

end BK9.V3
