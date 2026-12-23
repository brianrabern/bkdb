import Partition.Lift

/-! # A353 v2 VII §3. Closed subsets detect component mergers -/

namespace BK9.V3.Partition
open Finset GallaiForest

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {A B C : Finset V} {x : V}

/-- All unions of connected components of the induced graph on B. -/
noncomputable def closedSets (G : SimpleGraph V) (B : Finset V) : Finset (Finset V) := by
  classical
  exact B.powerset.filter (Closed G B)

omit [DecidableEq V] [DecidableRel G.Adj] in
@[simp] theorem mem_closedSets : A ∈ closedSets G B ↔ A ⊆ B ∧ Closed G B A := by
  classical
  simp [closedSets]

omit [DecidableRel G.Adj] in
theorem erase_closed (h : A ∈ closedSets G (insert x B)) (fresh : x ∉ B) :
    A.erase x ∈ closedSets G B := by
  obtain ⟨sub,cl⟩ := mem_closedSets.mp h
  refine mem_closedSets.mpr ⟨?_,?_⟩
  · exact fun _ hv => (mem_insert.mp (sub (mem_erase.mp hv).2)).resolve_left (mem_erase.mp hv).1
  intro u hu v hv e
  exact mem_erase.mpr ⟨fun h => fresh (h ▸ hv),
    cl _ (mem_erase.mp hu).2 _ (mem_insert_of_mem hv) e⟩

theorem closed_erase_count (contact : 0 < degIn G B x) :
    ((closedSets G (insert x B)).image fun A => A.erase x).card =
      (closedSets G (insert x B)).card := by
  obtain ⟨u,hit⟩ := card_pos.mp contact
  obtain ⟨ub,e⟩ := mem_anchors.mp hit
  apply card_image_iff.mpr
  intro A ha C hc eq
  have aa := (mem_closedSets.mp ha).2
  have cc := (mem_closedSets.mp hc).2
  change A.erase x = C.erase x at eq
  ext v
  by_cases same : v = x
  · subst v
    have lift {T : Finset V} (cl : Closed G (insert x B) T) :
        x ∈ T ↔ u ∈ T.erase x :=
      ⟨fun hx => mem_erase.mpr ⟨e.ne.symm,cl _ hx _ (mem_insert_of_mem ub) e⟩,
       fun hu => cl _ (mem_erase.mp hu).2 _ (mem_insert_self _ _) e.symm⟩
    rw [lift aa,lift cc,eq]
  simpa only [mem_erase,same,ne_eq,not_false_eq_true,true_and] using
    (show v ∈ A.erase x ↔ v ∈ C.erase x by rw [eq])

omit [DecidableRel G.Adj] in
theorem erased_subset (G : SimpleGraph V) (fresh : x ∉ B) :
    (closedSets G (insert x B)).image (fun A => A.erase x) ⊆ closedSets G B := by
  intro C h
  obtain ⟨A,ha,rfl⟩ := mem_image.mp h
  exact erase_closed ha fresh

theorem closed_le (fresh : x ∉ B) (contact : 0 < degIn G B x) :
    (closedSets G (insert x B)).card ≤ (closedSets G B).card := by
  rw [← closed_erase_count contact]
  exact card_le_card (erased_subset G fresh)

theorem Linked.closed_subset (h : Linked G B x) (fresh : x ∉ B) :
    closedSets G B ⊆ (closedSets G (insert x B)).image (fun A => A.erase x) := by
  intro A ha
  obtain ⟨sub,closed⟩ := mem_closedSets.mp ha
  have out : x ∉ A := fun m => fresh (sub m)
  by_cases hit : ∃ u ∈ A, G.Adj x u
  · obtain ⟨u,ua,e⟩ := hit
    refine mem_image.mpr ⟨insert x A,mem_closedSets.mpr
      ⟨insert_subset_insert _ sub,?_⟩,erase_insert out⟩
    intro v hv w hw vw
    rcases mem_insert.mp hw with rfl | wb
    · exact mem_insert_self _ _
    apply mem_insert_of_mem
    rcases mem_insert.mp hv with rfl | va
    · have path := h u (mem_anchors.mpr ⟨sub ua,e⟩) w (mem_anchors.mpr ⟨wb,vw⟩)
      clear hw wb vw
      induction path with
      | refl => exact ua
      | tail _ edge ih => exact closed _ ih _ edge.2 edge.1
    exact closed _ va _ wb vw
  refine mem_image.mpr ⟨A,mem_closedSets.mpr
    ⟨sub.trans (subset_insert _ _),?_⟩,erase_eq_of_notMem out⟩
  intro u hu v hv e
  exact closed _ hu _ ((mem_insert.mp hv).resolve_left fun eq => hit ⟨u,hu,eq ▸ e.symm⟩) e

theorem Linked.closed_eq (h : Linked G B x) (fresh : x ∉ B) (contact : 0 < degIn G B x) :
    (closedSets G (insert x B)).card = (closedSets G B).card :=
  le_antisymm (closed_le fresh contact)
    ((card_le_card (h.closed_subset fresh)).trans card_image_le)

theorem linked_of_closed_eq (fresh : x ∉ B) (contact : 0 < degIn G B x)
    (eq : (closedSets G (insert x B)).card = (closedSets G B).card) : Linked G B x := by
  classical
  have all := eq_of_subset_of_card_le (erased_subset G fresh)
    ((closed_erase_count contact).trans eq).ge
  intro u hu v hv
  obtain ⟨ub,xu⟩ := mem_anchors.mp hu
  obtain ⟨vb,xv⟩ := mem_anchors.mp hv
  let A := B.filter (Reach G B u)
  have old : A ∈ closedSets G B := mem_closedSets.mpr
    ⟨filter_subset _ _,fun _ ha _ hb e => mem_filter.mpr
      ⟨hb,(mem_filter.mp ha).2.tail ⟨e,hb⟩⟩⟩
  rw [← all] at old
  obtain ⟨C,hc,erase⟩ := mem_image.mp old
  have closed := (mem_closedSets.mp hc).2
  have uc : u ∈ C.erase x := by rw [erase]; exact mem_filter.mpr ⟨ub,.refl⟩
  have xc := closed _ (mem_erase.mp uc).2 _ (mem_insert_self _ _) xu.symm
  have vc : v ∈ C.erase x := mem_erase.mpr ⟨xv.ne.symm,closed _ xc _ (mem_insert_of_mem vb) xv⟩
  rw [erase] at vc
  exact (mem_filter.mp vc).2

end BK9.V3.Partition
