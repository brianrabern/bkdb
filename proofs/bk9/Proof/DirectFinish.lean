import DirectTwin

/-! # XIV §2. Completing a display with two repeats or a blank exterior row. -/
namespace BK9.V3.Direct
open Finset Reverse MuleLists MuleLemmas Tips
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {A R : Finset V} {q y s v a u : V} {c : V → ℕ}

theorem Saved.use (g : Saved G R c s v a u) :
    ∃ X ⊆ ({u} : Finset V), Good G c (R ∪ {s,v,a} ∪ X) ∧ c s = c v ∧
      ∃ w ∈ insert s X, c a = c w := by
  rcases g.second with h | ⟨e,k⟩
  · exact ⟨∅,empty_subset _,by simpa using g.good,g.first,s,mem_insert_self ..,h⟩
  · exact ⟨{u},Subset.refl _,by rw [union_singleton]; exact k,g.first,u,by simp,e⟩

namespace Frame
variable (f : Frame G A q y)

theorem repeated (hs : s ∈ A) (hv : v ∈ f.B) (eq : c s = c v) :
    ((A ∪ f.B).image c).card < (A ∪ f.B).card := by
  refine lt_of_le_of_ne card_image_le ?_
  intro e
  have sv := card_image_iff.mp e (mem_union_left _ hs) (mem_union_right _ hv) eq
  exact disjoint_left.mp f.separate hs (sv.symm ▸ hv)

variable [Fintype V] [DecidableRel G.Adj]

theorem finish (m : Minimum G) (hc : Good G c R) (dis : Disjoint f.T R)
    (hs : s ∈ A) (hv : v ∈ f.B) (si : s ∈ R) (vi : v ∈ R) (eq : c s = c v)
    (win : ∀ d, (∀ x ∈ R, d x = c x) →
      Forced f.T (A ∪ f.B) f.E d (R ∪ (A ∪ f.B)) → False) :
    Extends G c R ((A ∪ f.B) ∪ f.T) := by
  obtain ⟨d,keep,ok⟩ := f.centre.wings m hc dis
  have rep := f.repeated (c := d) hs hv (by rw [keep _ si,keep _ vi,eq])
  have h : Extends G d (R ∪ (A ∪ f.B)) f.T := by
    by_contra bad
    exact win _ keep (f.centre.failure ok (disjoint_union_right.mpr ⟨dis,f.apart⟩) rep bad)
  obtain ⟨t,k,g⟩ := h
  rw [union_assoc] at g
  exact ⟨t,fun _ i => (k _ (mem_union_left _ i)).trans (keep _ i),g⟩

theorem finish_repeat (m : Minimum G) (hc : Good G c R) (dis : Disjoint f.T R)
    (hs : s ∈ A) (hv : v ∈ f.B) (si : s ∈ R) (vi : v ∈ R) (eq : c s = c v)
    (ha : a ∈ f.E q) (ai : a ∈ R) (hu : u ∈ A ∪ f.B) (ui : u ∈ R) (rep : c a = c u) :
    Extends G c R ((A ∪ f.B) ∪ f.T) := by
  apply f.finish m hc dis hs hv si vi eq
  intro d old force
  apply disjoint_left.mp (force.avoid _ f.tip) (mem_image_of_mem d ha)
  exact mem_image.mpr ⟨u,hu,by rw [old _ ui,old _ ai,rep]⟩

theorem finish_blank (m : Minimum G) (hc : Good G c R) (dis : Disjoint f.T R)
    (hs : s ∈ A) (hv : v ∈ f.B) (si : s ∈ R) (vi : v ∈ R) (eq : c s = c v)
    (ha : a ∈ f.E q) (ao : a ∉ R) : Extends G c R ((A ∪ f.B) ∪ f.T) := by
  apply f.finish m hc dis hs hv si vi eq
  intro _ _ force
  exact disjoint_right.mp f.dis_wing (f.ext_base f.tip ha)
    ((mem_union.mp (force.full _ f.tip ha)).resolve_left ao)

include f in
theorem restore_y (m : Minimum G) (hc : Good G c R)
    (hs : s ∈ A) (h : ∀ x ∈ A, x ≠ s → x ∉ R) :
    ∃ d, (∀ x ∈ R, d x = c x) ∧ Good G d (insert y R) := by
  obtain ⟨_,i,_,j,k,e,l⟩ := f.two_blank hs h
  exact restore_one m hc i j k e l

theorem Twin.restore_contact {f : Frame G A q y} (t : f.Twin) (m : Minimum G)
    (hc : Good G c R) (dis : Disjoint f.T R) (ha : a ∈ f.E q) :
    ∃ d, (∀ x ∈ R, d x = c x) ∧ Good G d (insert a R) :=
  restore_one m hc (disjoint_left.mp dis f.tip) (disjoint_left.mp dis f.other)
    f.ne (t.hit ha _ f.tip) (t.hit ha _ f.other)

end Frame
end BK9.V3.Direct
