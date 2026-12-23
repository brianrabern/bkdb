import DensityArithmetic
import CriticalLists

/-!
# Colour-class contraction in a density counterexample

Adapted from Kostochka and Yancey, A Brooks-type result for sparse critical
graphs, §3, Claims 24–27. Use representatives in the original vertex type.
Keeping representatives of colours unused on the boundary is harmless here.
-/

namespace BK9.V3
open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S R T X : Finset V} {f : V → V}

/-- Contract the classes on R, making their representatives a clique. -/
def contractClasses (G : SimpleGraph V) (R : Finset V) (f : V → V) : SimpleGraph V where
  Adj u v :=
    (u ∈ R ∧ v ∈ R ∧ u ≠ v) ∨ (u ∉ R ∧ v ∉ R ∧ G.Adj u v) ∨
    (u ∈ R ∧ v ∉ R ∧ ∃ a ∈ R, f a = u ∧ G.Adj a v) ∨
    (v ∈ R ∧ u ∉ R ∧ ∃ b ∈ R, f b = v ∧ G.Adj b u)
  symm := by
    constructor
    intro u v h
    rcases h with ⟨a,b,d⟩ | ⟨a,b,e⟩ | h | h
    · exact .inl ⟨b,a,d.symm⟩
    · exact .inr (.inl ⟨b,a,e.symm⟩)
    · exact .inr (.inr (.inr h))
    · exact .inr (.inr (.inl h))
  loopless := by
    constructor
    intro u h
    rcases h with ⟨_,_,n⟩ | ⟨_,_,e⟩ | ⟨a,b,_⟩ | ⟨a,b,_⟩
    · exact n rfl
    · exact e.ne rfl
    · exact b a
    · exact b a

/-- A colouring encoded by at most four distinct representatives belonging to R. -/
structure ClassMap (G : SimpleGraph V) (R : Finset V) (f : V → V) : Prop where
  maps : ∀ v ∈ R, f v ∈ R
  four : (R.image f).card ≤ 4
  proper : ∀ u ∈ R, ∀ v ∈ R, G.Adj u v → f u ≠ f v

theorem FourOn.classMap {c : V → ℕ} (hc : FourOn G R c) (ne : R.Nonempty) :
    ∃ f, ClassMap G R f ∧ ∀ u ∈ R, c (f u) = c u := by
  classical
  obtain ⟨w, _⟩ := ne
  let pick (t : ℕ) := if h : ∃ u ∈ R, c u = t then h.choose else w
  have good (u) (hu : u ∈ R) : pick (c u) ∈ R ∧ c (pick (c u)) = c u := by
    have ex : ∃ a ∈ R, c a = c u := ⟨u, hu, rfl⟩
    unfold pick
    rw [dite_eq_left ex]
    exact ex.choose_spec
  refine ⟨pick ∘ c, ⟨fun u hu => (good u hu).1, ?_, ?_⟩, fun u hu => (good u hu).2⟩
  · have sub : R.image (pick ∘ c) ⊆ (range 4).image pick := by
      exact image_subset_iff.mpr fun u hu => mem_image_of_mem _ (mem_range.mpr (hc.bound u hu))
    exact (card_le_card sub).trans (card_image_le.trans (card_range _).le)
  · intro u hu v hv e eq
    exact hc.valid u hu v hv e (((good u hu).2.symm.trans (congrArg c eq)).trans (good v hv).2)

namespace ClassMap
variable (p : ClassMap G R f)
include p

theorem image_sub : R.image f ⊆ R := image_subset_iff.mpr p.maps

theorem smaller (sub : R ⊆ S) (large : 5 ≤ R.card) :
    (R.image f ∪ (S \ R)).card < S.card := by
  have := card_union_le (R.image f) (S \ R)
  have := card_sdiff_add_card_eq_card sub
  have := p.four
  omega

theorem bad (crit : CriticalOn G S) :
    ¬ ColOn (contractClasses G R f) (R.image f ∪ (S \ R)) 4 := by
  rintro ⟨c, bound, proper⟩
  let g (v) := if v ∈ R then f v else v
  have inside (v) (hv : v ∈ S) : g v ∈ R.image f ∪ (S \ R) := by
    unfold g
    split
    · exact mem_union_left _ (mem_image_of_mem _ (by assumption))
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hv, by assumption⟩)
  apply crit.bad
  refine ⟨c ∘ g, fun v hv => bound _ (inside _ hv), ?_⟩
  intro u hu v hv e
  apply proper _ (inside _ hu) _ (inside _ hv)
  by_cases a : u ∈ R <;> by_cases b : v ∈ R <;> simp only [g, a, b, ↓reduceIte]
  · exact .inl ⟨p.maps _ a, p.maps _ b, p.proper _ a _ b e⟩
  · exact .inr (.inr (.inl ⟨p.maps _ a, b, u, a, rfl, e⟩))
  · exact .inr (.inr (.inr ⟨p.maps _ b, a, v, b, rfl, e.symm⟩))
  · exact .inr (.inl ⟨a, b, e⟩)

end ClassMap

omit [DecidableEq V] in
theorem contractClasses_outside {u v : V} (hu : u ∉ R) (hv : v ∉ R) :
    (contractClasses G R f).Adj u v ↔ G.Adj u v := by
  simp [contractClasses, hu, hv]

omit [DecidableEq V] in
theorem contractClasses_links {u v : V} (hu : u ∉ R) (hv : v ∈ R) :
    (contractClasses G R f).Adj u v ↔ ∃ a ∈ R, f a = v ∧ G.Adj a u := by
  simp [contractClasses, hu, hv]

variable [DecidableRel G.Adj] [DecidableRel (contractClasses G R f).Adj]

/-- Contraction can merge parallel contacts. Only the inequality is required. -/
theorem contractClasses_crossing (sub : X ⊆ R) (dis : Disjoint R T) :
    crossing (contractClasses G R f) X T ≤ crossing G R T := by
  apply sum_le_sum
  intro v hv
  have out : v ∉ R := fun h => Finset.disjoint_left.mp dis h hv
  have incl : anchors (contractClasses G R f) X v ⊆ (anchors G R v).image f := by
    intro w hw
    obtain ⟨hw, e⟩ := mem_anchors.mp hw
    obtain ⟨a, ha, eq, edge⟩ := (contractClasses_links out (sub hw)).mp e
    exact mem_image.mpr ⟨a, mem_anchors.mpr ⟨ha, edge.symm⟩, eq⟩
  exact (card_le_card incl).trans card_image_le

theorem contractClasses_potential (sub : X ⊆ R) (dis : Disjoint R T) :
    potential G (R ∪ T) ≤ potential G R + potential (contractClasses G R f) (X ∪ T) -
      potential (contractClasses G R f) X := by
  have le : potential G T ≤ potential (contractClasses G R f) T := by
    apply potential_mono_edges
    intro u hu v hv e
    exact (contractClasses_outside (fun h => Finset.disjoint_left.mp dis h hu)
      (fun h => Finset.disjoint_left.mp dis h hv)).mp e
  have := contractClasses_crossing (G := G) (f := f) sub dis
  rw [potential_union G dis, potential_union _ (dis.mono_left sub)]
  omega

end BK9.V3
