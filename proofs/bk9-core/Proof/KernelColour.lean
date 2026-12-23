import KernelExistence

/-! # A kernel on every induced subset gives list-colourability -/

namespace BK9.V3
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {A B D : Finset V}
    {R : V → V → Prop} [DecidableRel R] {L : V → Finset ℕ}

/-- If a vertex loses a list colour it also loses an outgoing neighbour. -/
theorem KernelOrientation.list_col (o : KernelOrientation G A B R) (sub : D ⊆ A ∪ B)
    (large : ∀ v ∈ D, (D.filter (R v)).card < (L v).card) : ListCol G D L := by
  induction D using Finset.strongInductionOn generalizing L with
  | _ D ih =>
    rcases D.eq_empty_or_nonempty with rfl | ⟨u,hu⟩
    · exact ⟨fun _ => 0,by simp,by simp⟩
    obtain ⟨t,ht⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) (large _ hu))
    let W := D.filter fun v => t ∈ L v
    obtain ⟨K,k⟩ := o.kernel (show W ⊆ A ∪ B from (filter_subset ..).trans sub)
    obtain ⟨w,hw⟩ := k.nonempty ⟨u,mem_filter.mpr ⟨hu,ht⟩⟩
    have smaller : D \ K ⊂ D :=
      ⟨sdiff_subset,fun inc => (mem_sdiff.mp (inc (mem_filter.mp (k.sub hw)).1)).2 hw⟩
    have next : ∀ v ∈ D \ K, ((D \ K).filter (R v)).card < ((L v).erase t).card := by
      intro v hv
      obtain ⟨vd,vk⟩ := mem_sdiff.mp hv
      have lt := large _ vd
      have inc : (D \ K).filter (R v) ⊆ D.filter (R v) := filter_subset_filter _ sdiff_subset
      by_cases allowed : t ∈ L v
      · obtain ⟨a,ha,r⟩ := k.dominates v (mem_filter.mpr ⟨vd,allowed⟩) vk
        have drop : (D \ K).filter (R v) ⊂ D.filter (R v) := by
          refine ⟨inc, ?_⟩
          intro back
          have mem := back (mem_filter.mpr ⟨(mem_filter.mp (k.sub ha)).1,r⟩)
          exact (mem_sdiff.mp (mem_filter.mp mem).1).2 ha
        rw [card_erase_of_mem allowed]
        have := card_lt_card drop
        omega
      · rw [erase_eq_of_notMem allowed]
        exact lt_of_le_of_lt (card_le_card inc) lt
    obtain ⟨c,bound,valid⟩ := ih _ smaller (smaller.1.trans sub) next
    have diff (v) (vd : v ∈ D) (vk : v ∉ K) : c v ≠ t :=
      (mem_erase.mp (bound _ (mem_sdiff.mpr ⟨vd,vk⟩))).1
    refine ⟨fun v => if v ∈ K then t else c v, ?_, ?_⟩
    · intro v hv
      dsimp only
      split
      · exact (mem_filter.mp (k.sub (by assumption))).2
      · exact (mem_erase.mp (bound _ (mem_sdiff.mpr ⟨hv,by assumption⟩))).2
    · intro a ha b hb e
      by_cases ak : a ∈ K <;> by_cases bk : b ∈ K <;> simp only [ak,bk,↓reduceIte]
      · exact (k.independent _ ak _ bk e).elim
      · exact (diff _ hb bk).symm
      · exact diff _ ha ak
      · exact valid _ (mem_sdiff.mpr ⟨ha,ak⟩) _ (mem_sdiff.mpr ⟨hb,bk⟩) e

end BK9.V3
