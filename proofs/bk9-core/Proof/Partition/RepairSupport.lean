import Partition.OtherRelease

/-! # A353 v2 VI §2. A repair touching an opposite label forces a five-row support -/

namespace BK9.V3.Partition
open Finset

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {i x y z : V} {q : Position V} {R : Finset V}

/-- Any extra support row must be on the other side by the five contacts
at x. Then x, y and this row have six common neighbours. -/
theorem Repair.actual_eq (c : Repair G q x y) (m : Reverse.Minimum G) (g : Stable G q)
    (lab : q.left i = some (R,z)) (yr : y ∈ R) : actual G q i = insert x R := by
  have label := g.left.label _ _ _ lab
  have xr := c.actual_mem m g.toGood lab yr
  have sub := actual_in (G := G) .refl lab
  have cover := insert_subset xr sub
  have clique := g.terminal.actual_clique m g.toReady i
  have xy : G.Adj x y := clique xr (sub yr) (fun e => c.hole.1 (e.symm ▸ c.old))
  obtain ⟨degree,opp⟩ := g.primary.nonordinary_opposite (m.degree_le _) c.hole c.no c.big
  obtain ⟨_,same⟩ := g.primary.release_opposite c.hole m.degree_le c.no
    (mem_insert_of_mem c.old) c.free c.eq
  refine Subset.antisymm ?_ cover
  intro u hu
  by_contra outside
  have ux : u ≠ x := fun e => outside (mem_insert.mpr (.inl e))
  have ur : u ∉ R := fun h => outside (mem_insert_of_mem h)
  have off : u ∉ q.B := fun h => ur (g.terminal.actual_occupant m g.toReady .refl lab hu h)
  have xu := clique xr hu (Ne.symm ux)
  have yu := clique (sub yr) hu (fun e => ur (e ▸ yr))
  have uh := g.primary.no_extra (m.degree_le _) c.hole degree xu off
  have mem : u ∈ anchors G q.H x := mem_anchors.mpr ⟨uh,xu⟩
  have eq := same (anchors G q.H x) (filter_subset _ _) opp
    (not_disjoint_iff.mpr ⟨u,mem,mem_anchors.mpr ⟨uh,yu⟩⟩)
  have dis : Disjoint (R.erase y) ((anchors G q.H x).erase u) := g.primary.disj.mono
    ((erase_subset _ _).trans label.sub) ((erase_subset _ _).trans (filter_subset _ _))
  have hi := m.childMinimal.noSix x y u xy xu yu
    (R.erase y ∪ (anchors G q.H x).erase u) (by
      intro v hv
      rcases mem_union.mp hv with h | h
      · obtain ⟨ne,vr⟩ := mem_erase.mp h
        exact ⟨clique (sub vr) xr (fun e => c.hole.1 (e ▸ label.sub vr)),
          clique (sub vr) (sub yr) ne,clique (sub vr) hu (fun e => ur (e ▸ vr))⟩
      obtain ⟨ne,vp⟩ := mem_erase.mp h
      have hit := vp
      rw [eq] at hit
      exact ⟨(mem_anchors.mp vp).2.symm,(mem_anchors.mp hit).2.symm,
        opp.isClique vp mem ne⟩)
  rw [card_union_of_disjoint dis,card_erase_of_mem yr,card_erase_of_mem mem,
    label.four.card_eq,opp.card_eq] at hi
  omega

variable {p : Position V}

theorem Repair.forced (c : Repair G q x y) (m : Reverse.Minimum G) (b : Best G p q)
    (lab : q.left i = some (R,z)) (yr : y ∈ R) : x ∈ assigned G p := by
  by_contra no
  have g := b.stable m
  have stable := b.first.toStable
  have eq := (stable.actual_eq b.path i).trans (c.actual_eq m g lab yr)
  have mem : x ∈ actual G p i := by rw [eq]; simp
  have label := g.left.label _ _ _ lab
  have active : ¬ Excluded G p i := by
    rw [stable.excluded_eq b.path]
    exact g.active_at_hole m (c.actual_mem m g.toGood lab yr) c.hole
  have off : x ∉ p.B := fun h => no (mem_assigned.mpr ⟨i,active,mem,.inl h⟩)
  obtain ⟨U,u,old⟩ := stable.current_label m mem
  have orig := stable.left.label _ _ _ old
  have inc : U ⊆ R := by
    intro v hv
    have hit := actual_in (G := G) .refl old hv
    rw [eq] at hit
    exact (mem_insert.mp hit).resolve_left fun e => off (e ▸ orig.sub hv)
  have same := eq_of_subset_of_card_le inc (by rw [label.four.card_eq,orig.four.card_eq])
  have dy : y ∈ assigned G p := mem_assigned.mpr ⟨i,active,
    actual_in .refl old (same.symm ▸ yr),.inl (orig.sub (same.symm ▸ yr))⟩
  have none : ¬ Selected G p i := by
    intro sel
    obtain ⟨v,vf⟩ := card_pos.mp (show 0 < (freeRows G p i).card by have := sel.2; omega)
    have six := (mem_freeRows.mp vf).2.1
    rw [eq,card_insert_of_notMem (fun h => c.hole.1 (label.sub h)),label.four.card_eq] at six
    contradiction
  obtain ⟨r,step,left,right,_⟩ := c.move m g.toGood
  have le := (b.release_compare m step left right mem (fun sel => (none sel).elim)).2
  exact no (must_designate c.old dy le)

variable {j : V} {T : Finset V}

theorem Ordinary.no_completion (a : Ordinary G q i x R) (m : Reverse.Minimum G) (b : Best G p q)
    (lab : q.right j = some (T,z)) : ¬ Completes G T x := by
  intro hit
  have label := (b.stable m).right.label _ _ _ lab
  obtain ⟨y,hy,c⟩ := a.other_release m b (insert_subset_insert x label.sub) (label.four.insert hit)
  rw [erase_insert hit.outside] at hy
  exact disjoint_left.mp (b.first.toStable.disjoint_designations m)
    (mem_assigned.mpr ⟨i,a.designated m b⟩) (c.forced m b.flip lab hy)

theorem Ordinary.no_opposite (a : Ordinary G q i x R) (m : Reverse.Minimum G)
    (b : Best G p q) (j : V) : x ∉ actual G p.flip j := by
  intro mem
  rw [b.first.toStable.flip.actual_eq (walk_flip b.path)] at mem
  have h := (b.stable m).flip
  obtain ⟨T,u,lab⟩ := h.current_label m mem
  have hit := h.terminal.actual_support m h.toReady .refl lab mem
  exact a.no_completion m b lab (hit.resolve_left
    (fun ht => a.hole.2 ((h.left.label _ _ _ lab).sub ht)))

end BK9.V3.Partition
