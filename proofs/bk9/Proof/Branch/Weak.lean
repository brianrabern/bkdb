import Branch.Motion

/-! The local split arguments from lean-a021/Hyper/Low, with independence removed. -/
open Finset
namespace BK9.Branch
open Hyper
variable {V : Type} [DecidableEq V]

structure Four (E : Finset (Finset V)) : Prop where
  wf : WF E
  ncol : ¬ HCol E 4
  deg5 : ∀ v, Rem E 4 v → hdeg E v ≤ 5

variable {E : Finset (Finset V)} {x : V} {A B : Finset V}

theorem Four.four_le (hC : Four E) {v : V} (hv : Rem E 4 v) : 4 ≤ hdeg E v :=
  le_hdeg_of_rem hC.wf hC.ncol hv

theorem Four.wf_side (hC : Four E) (X : Finset V) : WF (inside E X) :=
  hC.wf.mono (inside_subset E X)


section Tight

variable (hC : Four E) (ho : OptSplit E x A B) (hT : hdeg (inside E (insert x A)) x = 2)

include hC ho hT in
theorem Four.sideOpt :
    ∀ u, Rem (inside E (insert x A)) 2 u → hdeg (inside E (insert x A)) u ≤ 2 :=
  fun _ hu => hT ▸ ho.side_le hC.ncol hC.wf hu

include hC ho in
theorem self_mem_smark : x ∈ smark E x A :=
  (mem_markOf (hC.wf_side _) (ho.1.not_hcol_side hC.ncol)).mpr ho.1.rem_side

include hC ho hT in
theorem smark_hdeg {u : V} (hu : u ∈ smark E x A) : hdeg (inside E (insert x A)) u = 2 :=
  markOf_hdeg (hC.wf_side _) (ho.1.not_hcol_side hC.ncol) (hC.sideOpt ho hT) hu

include hC ho hT in
theorem smark_closed {e : Finset V} (he : e ∈ E) (heA : e ⊆ insert x A) {u : V} (hue : u ∈ e)
    (hu : u ∈ smark E x A) : e ⊆ smark E x A :=
  markOf_closed (hC.wf_side _) (ho.1.not_hcol_side hC.ncol) (hC.sideOpt ho hT)
    (mem_inside.mpr ⟨he, heA⟩) hue hu

include hC ho hT in
theorem smark_ordinary {e : Finset V} (he : e ∈ E) (heA : e ⊆ insert x A) {u : V} (hue : u ∈ e)
    (hu : u ∈ smark E x A) : e.card = 2 :=
  markOf_ordinary (hC.wf_side _) (ho.1.not_hcol_side hC.ncol) (hC.sideOpt ho hT)
    (mem_inside.mpr ⟨he, heA⟩) hue hu

include hC ho hT in
/-- A vertex of the mark is the hole of an optimal split with the same other side. -/
theorem Four.move_smark {u : V} (hu : u ∈ smark E x A) :
    OptSplit E u ((insert x A).erase u) B :=
  ho.move hC.ncol hC.wf ((mem_markOf (hC.wf_side _) (ho.1.not_hcol_side hC.ncol)).mp hu)
    (by rw [smark_hdeg hC ho hT hu, hT])

include hC ho hT in
theorem rem_of_mem_smark {u : V} (hu : u ∈ smark E x A) : Rem E 4 u :=
  (hC.move_smark ho hT hu).1.rem

include hC ho hT in
theorem hdeg_of_mem_smark {u : V} (hu : u ∈ smark E x A) : hdeg E u = 4 ∨ hdeg E u = 5 := by
  have h1 := hC.four_le (rem_of_mem_smark hC ho hT hu)
  have h2 := hC.deg5 u (rem_of_mem_smark hC ho hT hu)
  omega


include hC ho hT in
theorem tight_move {u : V} (hu : u ∈ smark E x A) :
    hdeg (inside E (insert u ((insert x A).erase u))) u = 2 := by
  rw [insert_erase (smark_subset hu)]
  exact smark_hdeg hC ho hT hu


end Tight

section LowSplit

variable (hC : Four E) (hl : LowSplit E x A B)

include hC hl in
theorem Four.tight : hdeg (inside E (insert x A)) x = 2 := by
  have h1 := hl.1.1.two_le_side hC.wf hC.ncol
  have h2 := hl.1.1.symm.two_le_side hC.wf hC.ncol
  have h3 := hl.1.1.side_add_le hC.wf
  have h4 := hl.2
  omega
include hC hl in
/-- Every edge at a low hole lies inside one of the two sides. -/
theorem Four.edge {e : Finset V} (he : e ∈ E) (hx : x ∈ e) :
    e ⊆ insert x A ∨ e ⊆ insert x B := by
  by_contra hno
  push Not at hno
  have hTA := hC.tight hl
  have hTB := hC.tight hl.symm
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
theorem Four.edge_card {e : Finset V} (he : e ∈ E) (hx : x ∈ e) : e.card = 2 := by
  rcases hC.edge hl he hx with h | h
  · exact smark_ordinary hC hl.1 (hC.tight hl) he h hx (self_mem_smark hC hl.1)
  · exact smark_ordinary hC hl.1.symm (hC.tight hl.symm) he h hx (self_mem_smark hC hl.1.symm)

include hC hl in
/-- A neighbour of a low hole lies on the mark of its side. -/
theorem Four.nbr {a : V} (ha : ({x, a} : Finset V) ∈ E) (hax : a ≠ x) :
    (a ∈ A ∧ a ∈ smark E x A) ∨ (a ∈ B ∧ a ∈ smark E x B) := by
  have hxe : x ∈ ({x, a} : Finset V) := by simp
  have hae : a ∈ ({x, a} : Finset V) := by simp
  rcases hC.edge hl ha hxe with h | h
  · exact Or.inl ⟨(mem_insert.mp (h hae)).resolve_left hax,
      smark_closed hC hl.1 (hC.tight hl) ha h hxe (self_mem_smark hC hl.1) hae⟩
  · exact Or.inr ⟨(mem_insert.mp (h hae)).resolve_left hax,
      smark_closed hC hl.1.symm (hC.tight hl.symm) ha h hxe (self_mem_smark hC hl.1.symm) hae⟩

end LowSplit

/-- A low vertex of a mark is the hole of a low split with the same other side. -/
theorem Four.of_smark (hC : Four E) (ho : OptSplit E x A B)
    (hT : hdeg (inside E (insert x A)) x = 2) {u : V} (hu : u ∈ smark E x A)
    (hlow : hdeg E u = 4) : LowSplit E u ((insert x A).erase u) B :=
  ⟨hC.move_smark ho hT hu, hlow⟩

end BK9.Branch
