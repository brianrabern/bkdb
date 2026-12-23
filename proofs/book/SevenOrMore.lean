import SameLabel

/-!
# Direct supply for all carriers of order seven or eight

No vacancy route or private-vertex count is assumed. A blocking five
would force a pair of twins. The twins would put the mover in a seven,
where the existing large-swap lemma gives the insertion immediately.
-/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {s r : Sides V} {b : Bool} {x w : V}

theorem seven_free (m : Reverse.Minimum G) (cs : P.With G r s)
    (mob : P.mobile G s b x) (rx : Release G (s b) x)
    (big : 7 ≤ (carrier G (anchors G (s (!b)) x)).card)
    (hw : w ∈ anchors G (s (!b)) x) : Free G (insert w ((s b).erase x)) := by
  let Q := anchors G (s (!b)) x
  let D := carrier G Q
  have f : Face G (s (!b)) Q := rx.face m cs.1
  have c : Completes G Q x := fun _ hv => (mem_anchors.mp hv).2
  have xm : x ∈ D := mem_carrier.mpr (.inr c)
  have wm : w ∈ D := contained G Q hw
  have all := (recorded m cs mob rx).2
  have valid := (cs.1 b).1
  by_contra no
  obtain ⟨F,sub,five,wf⟩ := activation (valid.left.mono (erase_subset _ _)) no
  have see : ∀ v ∈ D ∪ F, v ≠ w → G.Adj w v := by
    intro v hv ne
    rcases mem_union.mp hv with h | h
    · exact f.sees hw h ne
    exact five.isClique wf h ne.symm
  have bound := (le_degIn_of_subset (G := G) (v := w) (erase_subset w (D ∪ F))
    (fun _ h => see _ (mem_erase.mp h).2 (mem_erase.mp h).1)).trans
      ((degIn_le_degree _ _).trans (m.degree_le w))
  rw [card_erase_of_mem (mem_union_left _ wm)] at bound
  have ct := card_union_add_card_inter D F
  rw [five.card_eq] at ct
  change 7 ≤ D.card at big
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < ((D ∩ F).erase w).card by
    rw [card_erase_of_mem (mem_inter.mpr ⟨wm,wf⟩)]; omega)
  obtain ⟨zw,df⟩ := mem_erase.mp hz
  obtain ⟨zd,zf⟩ := mem_inter.mp df
  have miss (v : V) (vf : v ∈ F) (ne : v ≠ w) : v ∉ insert x Q := by
    obtain ⟨vx,own⟩ := mem_erase.mp ((mem_insert.mp (sub vf)).resolve_left ne)
    exact fun h => Finset.disjoint_left.mp valid.disj own (f.sub ((mem_insert.mp h).resolve_left vx))
  have out := miss z zf zw
  have five' := f.four.insert c
  have six : G.IsNClique 6 (insert z (insert x Q)) := by
    apply five'.insert
    intro v hv
    rcases mem_insert.mp hv with rfl | h
    · exact (all _ zd (fun e => out (mem_insert.mpr (.inl e)))).symm
    exact (f.sees h zd (fun e => out (mem_insert_of_mem (e ▸ h)))).symm
  have eq : F ∩ insert z (insert x Q) = {z,w} := by
    ext v
    simp only [mem_inter,mem_insert,mem_singleton]
    have ww : w ∈ insert x Q := mem_insert_of_mem hw
    grind
  have twin := shared_twins m five six (by rw [eq,card_pair zw])
    (show w ∈ _ by rw [eq]; simp) (show z ∈ _ by rw [eq]; simp) zw.symm
  obtain ⟨u,du,off⟩ := not_subset.mp (show ¬ D ⊆ insert z (insert x Q) from
    fun h => (by have := card_le_card h; rw [six.card_eq] at this; omega))
  have seven : G.IsNClique 7 (insert u (insert z (insert x Q))) := by
    have uz : u ≠ z := fun e => off (mem_insert.mpr (.inl e))
    have uq : u ∉ Q := fun h => off (mem_insert_of_mem (mem_insert_of_mem h))
    apply six.insert
    intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · have uw : u ≠ w := fun e => uq (e.symm ▸ hw)
      exact ((twin.2 _ uw uz).mp (f.sees hw du uw)).symm
    rcases mem_insert.mp hv with rfl | h
    · exact (all _ du (fun e => off (mem_insert_of_mem (mem_insert.mpr (.inl e))))).symm
    exact (f.sees h du (fun e => uq (e ▸ h))).symm
  have large : Large G x := ⟨_,seven,mem_insert_of_mem (mem_insert_of_mem (mem_insert_self ..))⟩
  exact no (large_free m valid.toValid large f.four hw)

/-- Removing one occupant leaves three universal vertices shared by
the old carrier and any new completion. Their union has order at most eight. -/
theorem eight_permission (m : Reverse.Minimum G) (cs : P.With G r s)
    (rx : Release G (s b) x) (big : 8 ≤ (carrier G (anchors G (s (!b)) x)).card)
    (hw : w ∈ anchors G (s (!b)) x) : Permitted G (insert x (anchors G (s (!b)) x)) w := by
  intro z out hit
  by_contra no
  let Q := anchors G (s (!b)) x
  let D := carrier G Q
  have f : Face G _ Q := rx.face m cs.1
  have off : z ∉ D := fun h => no (f.sees hw h
    (fun e => out (mem_insert_of_mem (e.symm ▸ hw)))).symm
  have sub : Q.erase w ⊆ insert z D := (erase_subset ..).trans
    ((contained G Q).trans (subset_insert ..))
  have size : 3 ≤ (Q.erase w).card := by rw [card_erase_of_mem hw,f.four.card_eq]
  have cap := BK9.F.Parts.small m sub size (by
    intro v hv u hu ne
    rcases mem_insert.mp hu with rfl | h
    · exact (hit v (mem_erase.mpr ⟨(mem_erase.mp hv).1,
        mem_insert_of_mem (mem_of_mem_erase hv)⟩)).symm
    exact f.sees (mem_of_mem_erase hv) h ne)
  rw [card_insert_of_notMem off] at cap
  change 8 ≤ D.card at big
  omega

#print axioms seven_free
#print axioms eight_permission
end ThreeEdges.Support.Policy
