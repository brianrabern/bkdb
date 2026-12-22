import ThreeTipsMatch

/-! A353 v2 XII §1. Two disjoint matched triangles violate the low Gallai property. -/

namespace BK9.V3.Partition.ThreeTips
open Finset GallaiForest

variable {V : Type} [DecidableEq V] {J G : SimpleGraph V} [DecidableRel J.Adj]
  {A B C D W Y E : Finset V} {x y : V}

theorem Match.reach (a : Match J W Y A) (hy : y ∈ Y)
    (safe : ∀ v ∈ A, J.Adj v y → v ∈ E) (u) (hu : u ∈ A) (ue : u ∈ E) :
    Reach J E y u := by
  obtain ⟨v,hv,e⟩ := a.hit y hy
  by_cases vu : v = u
  · subst v
    exact .single ⟨e,ue⟩
  exact (Relation.ReflTransGen.single ⟨e,safe v hv e.symm⟩).tail ⟨a.clique v hv u hu vu,ue⟩

theorem connected (a : Match J W Y A) (b : Match J W Y B) (dis : Disjoint A B)
    (size : Y.card = 3) (sub : E ⊆ Y ∪ (A ∪ B))
    (loss : ((Y ∪ (A ∪ B)) \ E).card ≤ 1) : ConnOn J E := by
  have only (v) (hv : v ∈ Y ∪ (A ∪ B)) (nv : v ∉ E)
      (u) (hu : u ∈ Y ∪ (A ∪ B)) (nu : u ∉ E) : v = u :=
    card_le_one.mp loss v (mem_sdiff.mpr ⟨hv,nv⟩) u (mem_sdiff.mpr ⟨hu,nu⟩)
  have safe : ∃ y ∈ Y, y ∈ E ∧ ∀ v ∈ A ∪ B, J.Adj v y → v ∈ E := by
    by_cases all : A ∪ B ⊆ E
    · have short : (Y \ E).card ≤ 1 :=
        (card_le_card (sdiff_subset_sdiff (show Y ⊆ Y ∪ (A ∪ B) from subset_union_left)
          (Subset.refl E))).trans loss
      obtain ⟨y,hy,h⟩ := exists_mem_notMem_of_card_lt_card (show (Y \ E).card < Y.card by omega)
      exact ⟨y,hy,by_contra fun no => h (mem_sdiff.mpr ⟨hy,no⟩),fun _ hv _ => all hv⟩
    obtain ⟨v,hv,no⟩ := not_subset.mp all
    have one : degIn J Y v = 1 :=
      (mem_union.mp hv).elim (a.one _) (b.one _)
    obtain ⟨y,hy,miss⟩ := exists_mem_notMem_of_card_lt_card
      (show (insert v (anchors J Y v)).card < Y.card from
        lt_of_le_of_lt (card_insert_le ..) (by unfold degIn at one; omega))
    have hv' : v ∈ Y ∪ (A ∪ B) := mem_union_right _ hv
    refine ⟨y,hy,?_,?_⟩
    · by_contra out
      exact miss (mem_insert.mpr (.inl (only y (mem_union_left _ hy) out v hv' no)))
    intro u hu e
    by_contra out
    have eq := only u (mem_union_right _ hu) out v hv' no
    exact miss (mem_insert_of_mem (mem_anchors.mpr ⟨hy,eq ▸ e⟩))
  obtain ⟨y,hy,ye,valid⟩ := safe
  have path (u) (hu : u ∈ A ∪ B) (ue : u ∈ E) : Reach J E y u := by
    rcases mem_union.mp hu with h | h
    · exact a.reach hy (fun _ i => valid _ (mem_union_left _ i)) u h ue
    exact b.reach hy (fun _ i => valid _ (mem_union_right _ i)) u h ue
  apply connOn_of_root ye
  intro u ue
  rcases mem_union.mp (sub ue) with h | h
  · obtain ⟨v,hv,uv⟩ := a.hit u h
    obtain ⟨w,hw,uw⟩ := b.hit u h
    have va : v ∈ A ∪ B := mem_union_left _ hv
    have wb : w ∈ A ∪ B := mem_union_right _ hw
    by_cases ve : v ∈ E
    · exact (path _ va ve).tail ⟨uv.symm,ue⟩
    have we : w ∈ E := by
      by_contra nw
      have eq := only v (mem_union_right _ va) ve w (mem_union_right _ wb) nw
      exact disjoint_left.mp dis hv (eq.symm ▸ hw)
    exact (path _ wb we).tail ⟨uw.symm,ue⟩
  exact path _ h ue

theorem no_matches (crit : CriticalOn J W) (a : Match J W Y A) (b : Match J W Y B)
    (dis : Disjoint A B) (apart : Disjoint A Y) (size : Y.card = 3)
    (low : Y ⊆ lowPart J 4 W) (ind : Indep J Y) : False := by
  let F := Y ∪ (A ∪ B)
  have two : TwoConnOn J F := by
    refine ⟨connected a b dis size Subset.rfl (by simp [F]),?_⟩
    intro v _
    apply connected a b dis size (erase_subset ..)
    apply card_le_one.mpr
    intro u hu w hw
    simp only [mem_sdiff,mem_erase] at hu hw
    grind
  rcases crit.low_gallai F (union_subset low (union_subset a.low b.low)) two with cl | cy
  · obtain ⟨u,hu,v,hv,diff⟩ := one_lt_card.mp (show 1 < Y.card by omega)
    exact ind _ hu _ hv (cl _ (mem_union_left _ hu) _ (mem_union_left _ hv) diff)
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < A.card by rw [a.size];decide)
  have au : A ⊆ F := subset_union_left.trans subset_union_right
  have inc : A.erase u ⊆ anchors J A u := fun _ h =>
    mem_anchors.mpr ⟨(mem_erase.mp h).2,a.clique _ hu _ (mem_erase.mp h).2 (mem_erase.mp h).1.symm⟩
  have d : (A.erase u).card ≤ degIn J A u := card_le_card inc
  rw [card_erase_of_mem hu,a.size] at d
  have k := degIn_mono (G := J) (union_subset au (show Y ⊆ F from subset_union_left)) u
  rw [degIn_union apart,a.one u hu,cy.2.2.2 _ (au hu)] at k
  omega

theorem Remainder.impossible (r : Remainder J W Y D x) (free : Free J W)
    (low : Y ⊆ lowPart J 4 W) (ind : Indep J Y) (tree : Tree G C)
    (edges : J ≤ G) (sub : D ⊆ C) (ne : D.Nonempty) : False := by
  rcases leaves tree edges sub with small | ⟨S,hs,T,ht,dis,s,t⟩
  · exact r.not_small free low ne small
  obtain ⟨A,ha,a⟩ := r.matching free low hs s
  obtain ⟨B,hb,b⟩ := r.matching free low ht t
  exact no_matches r.crit a b (dis.mono ha hb)
    (sdiff_disjoint.mono_left (ha.trans (hs.trans r.sub))) r.size low ind

end BK9.V3.Partition.ThreeTips
