import Hyper.Mark

/-!
# Low holes (v3 note A-019 §1)

`Ctx E` collects the hypotheses of the four-colour lemma.  A vertex is *low* if it is removable
of degree four.  At an optimal split whose hole is low, both sides are tight, every edge at the
hole is ordinary and lies in one of the two sides, and each side carries a mark.

* `LowSplit.tight`, `LowSplit.edge`, `LowSplit.edge_card`, `LowSplit.nbr`.
* `OptSplit.move_smark`, `rem_of_mem_smark`: vertices of a mark can become the hole and are
  removable in `E`.
* `exists_low_edge`: every mark has two adjacent low vertices.
-/

open Finset

namespace BK9.Hyper

variable {V : Type*} [DecidableEq V]

/-- The hypotheses of the four-colour lemma (A-019 §1). -/
structure Ctx (E : Finset (Finset V)) : Prop where
  wf : WF E
  ncol : ¬ HCol E 4
  deg5 : ∀ v, Rem E 4 v → hdeg E v ≤ 5
  ind : ∀ u v, Rem E 4 u → Rem E 4 v → hdeg E u = 5 → hdeg E v = 5 → ¬ OAdj E u v

/-- Removable of degree four. -/
def Low (E : Finset (Finset V)) (v : V) : Prop := Rem E 4 v ∧ hdeg E v = 4

/-- An optimal split whose hole is low. -/
def LowSplit (E : Finset (Finset V)) (x : V) (A B : Finset V) : Prop :=
  OptSplit E x A B ∧ hdeg E x = 4

/-- The mark on the side `A` of a split with hole `x`. -/
noncomputable def smark (E : Finset (Finset V)) (x : V) (A : Finset V) : Finset V :=
  markOf (inside E (insert x A))

variable {E : Finset (Finset V)} {x : V} {A B : Finset V}

theorem Ctx.four_le (hC : Ctx E) {v : V} (hv : Rem E 4 v) : 4 ≤ hdeg E v :=
  le_hdeg_of_rem hC.wf hC.ncol hv

theorem Ctx.wf_side (hC : Ctx E) (X : Finset V) : WF (inside E X) :=
  hC.wf.mono (inside_subset E X)

/-- The edges at the hole inside the two sides are different. -/
theorem Split.side_disjoint (hwf : WF E) (hs : Split E x A B) {e : Finset V} (he : e ∈ E)
    (hA : e ⊆ insert x A) (hB : e ⊆ insert x B) : False := by
  have hsub : e ⊆ {x} := by
    intro w hw
    rw [mem_singleton]
    by_contra hne
    exact disjoint_left.mp hs.2.2.1 ((mem_insert.mp (hA hw)).resolve_left hne)
      ((mem_insert.mp (hB hw)).resolve_left hne)
  have h1 := card_le_card hsub
  have h2 := hwf e he
  rw [card_singleton] at h1
  omega

section Tight

variable (hC : Ctx E) (ho : OptSplit E x A B) (hT : hdeg (inside E (insert x A)) x = 2)

include hC ho hT in
theorem OptSplit.sideOpt :
    ∀ u, Rem (inside E (insert x A)) 2 u → hdeg (inside E (insert x A)) u ≤ 2 :=
  fun _ hu => hT ▸ ho.side_le hC.ncol hC.wf hu

include hC ho in
theorem self_mem_smark : x ∈ smark E x A :=
  (mem_markOf (hC.wf_side _) (ho.1.not_hcol_side hC.ncol)).mpr ho.1.rem_side

theorem smark_subset : smark E x A ⊆ insert x A := by
  intro u hu
  have hv : u ∈ verts (inside E (insert x A)) := by
    simp only [smark, markOf, mem_filter] at hu
    exact hu.1
  obtain ⟨e, he, hue⟩ := mem_verts.mp hv
  exact (mem_inside.mp he).2 hue

include hC ho hT in
theorem smark_hdeg {u : V} (hu : u ∈ smark E x A) : hdeg (inside E (insert x A)) u = 2 :=
  markOf_hdeg (hC.wf_side _) (ho.1.not_hcol_side hC.ncol) (ho.sideOpt hC hT) hu

include hC ho hT in
theorem smark_closed {e : Finset V} (he : e ∈ E) (heA : e ⊆ insert x A) {u : V} (hue : u ∈ e)
    (hu : u ∈ smark E x A) : e ⊆ smark E x A :=
  markOf_closed (hC.wf_side _) (ho.1.not_hcol_side hC.ncol) (ho.sideOpt hC hT)
    (mem_inside.mpr ⟨he, heA⟩) hue hu

include hC ho hT in
theorem smark_ordinary {e : Finset V} (he : e ∈ E) (heA : e ⊆ insert x A) {u : V} (hue : u ∈ e)
    (hu : u ∈ smark E x A) : e.card = 2 :=
  markOf_ordinary (hC.wf_side _) (ho.1.not_hcol_side hC.ncol) (ho.sideOpt hC hT)
    (mem_inside.mpr ⟨he, heA⟩) hue hu

include hC ho hT in
/-- A vertex of the mark is the hole of an optimal split with the same other side. -/
theorem OptSplit.move_smark {u : V} (hu : u ∈ smark E x A) :
    OptSplit E u ((insert x A).erase u) B :=
  ho.move hC.ncol hC.wf ((mem_markOf (hC.wf_side _) (ho.1.not_hcol_side hC.ncol)).mp hu)
    (by rw [smark_hdeg hC ho hT hu, hT])

include hC ho hT in
theorem rem_of_mem_smark {u : V} (hu : u ∈ smark E x A) : Rem E 4 u :=
  (ho.move_smark hC hT hu).1.rem

include hC ho hT in
theorem hdeg_of_mem_smark {u : V} (hu : u ∈ smark E x A) : hdeg E u = 4 ∨ hdeg E u = 5 := by
  have h1 := hC.four_le (rem_of_mem_smark hC ho hT hu)
  have h2 := hC.deg5 u (rem_of_mem_smark hC ho hT hu)
  omega

theorem smark_move_eq {u : V} (hu : u ∈ insert x A) :
    smark E u ((insert x A).erase u) = smark E x A := by
  unfold smark
  rw [insert_erase hu]

include hC ho hT in
theorem tight_move {u : V} (hu : u ∈ smark E x A) :
    hdeg (inside E (insert u ((insert x A).erase u))) u = 2 := by
  rw [insert_erase (smark_subset hu)]
  exact smark_hdeg hC ho hT hu

include hC ho hT in
/-- **Every mark has two adjacent lows** (otherwise highs against lows is a 2-colouring). -/
theorem exists_low_edge :
    ∃ u v, u ∈ smark E x A ∧ v ∈ smark E x A ∧ Low E u ∧ Low E v ∧ u ≠ v ∧
      ({u, v} : Finset V) ∈ E := by
  by_contra hno
  push Not at hno
  have hwfA := hC.wf_side (insert x A)
  have hFA := ho.1.not_hcol_side hC.ncol
  obtain ⟨c₂, h21, h22⟩ := ho.1.rem_side
  refine hFA ⟨fun v => if v ∈ smark E x A then (if hdeg E v = 5 then 1 else 0) else c₂ v,
    fun v => ?_, fun g hg => ?_⟩
  · by_cases hv : v ∈ smark E x A
    · simp only [hv, ite_true]
      split_ifs <;> norm_num
    · simp only [hv, ite_false]
      exact h21 v
  · obtain ⟨hgE, hgA⟩ := mem_inside.mp hg
    by_cases hgM : ∃ w ∈ g, w ∈ smark E x A
    · obtain ⟨w, hwg, hw⟩ := hgM
      have hsub := smark_closed hC ho hT hgE hgA hwg hw
      obtain ⟨a, haw, rfl⟩ := eq_pair_of_card_two (smark_ordinary hC ho hT hgE hgA hwg hw) hwg
      have ha : a ∈ smark E x A := hsub (by simp)
      refine ⟨w, by simp, a, by simp, ?_⟩
      simp only [hw, ha, ite_true]
      have hrw := rem_of_mem_smark hC ho hT hw
      have hra := rem_of_mem_smark hC ho hT ha
      rcases hdeg_of_mem_smark hC ho hT hw with h4 | h5 <;>
        rcases hdeg_of_mem_smark hC ho hT ha with h4' | h5'
      · exact absurd hgE (hno w a hw ha ⟨hrw, h4⟩ ⟨hra, h4'⟩ haw.symm)
      · simp [h4, h5']
      · simp [h5, h4']
      · exact absurd ⟨haw.symm, hgE⟩ (hC.ind w a hrw hra h5 h5')
    · push Not at hgM
      have hxg : x ∉ g := fun h => hgM x h (self_mem_smark hC ho)
      obtain ⟨a, ha, b, hb, hab⟩ := h22 g (mem_del.mpr ⟨hg, hxg⟩)
      refine ⟨a, ha, b, hb, ?_⟩
      simp only [hgM a ha, hgM b hb, ite_false]
      exact hab

end Tight

section LowSplit

variable (hC : Ctx E) (hl : LowSplit E x A B)

theorem LowSplit.symm (hl : LowSplit E x A B) : LowSplit E x B A := ⟨hl.1.symm, hl.2⟩

include hC hl in
theorem LowSplit.tight : hdeg (inside E (insert x A)) x = 2 := by
  have h1 := hl.1.1.two_le_side hC.wf hC.ncol
  have h2 := hl.1.1.symm.two_le_side hC.wf hC.ncol
  have h3 := hl.1.1.side_add_le hC.wf
  have h4 := hl.2
  omega

include hl in
theorem LowSplit.low : Low E x := ⟨hl.1.1.rem, hl.2⟩

include hC hl in
/-- Every edge at a low hole lies inside one of the two sides. -/
theorem LowSplit.edge {e : Finset V} (he : e ∈ E) (hx : x ∈ e) :
    e ⊆ insert x A ∨ e ⊆ insert x B := by
  by_contra hno
  push Not at hno
  have hTA := hl.tight hC
  have hTB := hl.symm.tight hC
  have hdis : Disjoint ((inside E (insert x A)).filter fun e => x ∈ e)
      ((inside E (insert x B)).filter fun e => x ∈ e) := by
    rw [disjoint_left]
    intro g h1 h2
    exact hl.1.1.side_disjoint hC.wf (mem_inside.mp (mem_filter.mp h1).1).1
      (mem_inside.mp (mem_filter.mp h1).1).2 (mem_inside.mp (mem_filter.mp h2).1).2
  have hsub : insert e (((inside E (insert x A)).filter fun e => x ∈ e) ∪
      ((inside E (insert x B)).filter fun e => x ∈ e)) ⊆ E.filter fun e => x ∈ e := by
    intro g hg
    rcases mem_insert.mp hg with rfl | hg
    · exact mem_filter.mpr ⟨he, hx⟩
    · rcases mem_union.mp hg with h | h
      · exact mem_filter.mpr ⟨(mem_inside.mp (mem_filter.mp h).1).1, (mem_filter.mp h).2⟩
      · exact mem_filter.mpr ⟨(mem_inside.mp (mem_filter.mp h).1).1, (mem_filter.mp h).2⟩
  have hnot : e ∉ ((inside E (insert x A)).filter fun e => x ∈ e) ∪
      ((inside E (insert x B)).filter fun e => x ∈ e) := by
    intro h
    rcases mem_union.mp h with h | h
    · exact hno.1 (mem_inside.mp (mem_filter.mp h).1).2
    · exact hno.2 (mem_inside.mp (mem_filter.mp h).1).2
  have hcard := card_le_card hsub
  rw [card_insert_of_notMem hnot, card_union_of_disjoint hdis] at hcard
  unfold hdeg at hTA hTB
  have := hl.2
  unfold hdeg at this
  omega

include hC hl in
theorem LowSplit.edge_card {e : Finset V} (he : e ∈ E) (hx : x ∈ e) : e.card = 2 := by
  rcases hl.edge hC he hx with h | h
  · exact smark_ordinary hC hl.1 (hl.tight hC) he h hx (self_mem_smark hC hl.1)
  · exact smark_ordinary hC hl.1.symm (hl.symm.tight hC) he h hx (self_mem_smark hC hl.1.symm)

include hC hl in
/-- A neighbour of a low hole lies on the mark of its side. -/
theorem LowSplit.nbr {a : V} (ha : ({x, a} : Finset V) ∈ E) (hax : a ≠ x) :
    (a ∈ A ∧ a ∈ smark E x A) ∨ (a ∈ B ∧ a ∈ smark E x B) := by
  have hxe : x ∈ ({x, a} : Finset V) := by simp
  have hae : a ∈ ({x, a} : Finset V) := by simp
  rcases hl.edge hC ha hxe with h | h
  · exact Or.inl ⟨(mem_insert.mp (h hae)).resolve_left hax,
      smark_closed hC hl.1 (hl.tight hC) ha h hxe (self_mem_smark hC hl.1) hae⟩
  · exact Or.inr ⟨(mem_insert.mp (h hae)).resolve_left hax,
      smark_closed hC hl.1.symm (hl.symm.tight hC) ha h hxe (self_mem_smark hC hl.1.symm) hae⟩

end LowSplit

/-- A low vertex of a mark is the hole of a low split with the same other side. -/
theorem LowSplit.of_smark (hC : Ctx E) (ho : OptSplit E x A B)
    (hT : hdeg (inside E (insert x A)) x = 2) {u : V} (hu : u ∈ smark E x A)
    (hlow : hdeg E u = 4) : LowSplit E u ((insert x A).erase u) B :=
  ⟨ho.move_smark hC hT hu, hlow⟩

end BK9.Hyper
