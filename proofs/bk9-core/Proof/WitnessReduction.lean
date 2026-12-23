import ReserveRows
import SplitEight
import Partition.Saturation

/-! # Supplying the graph bounds from a primary-minimum partition witness -/

namespace BK9.V3.Partition.Witness
open Finset SimpleGraph HighLabels
variable {V : Type*} [DecidableEq V] [Fintype V] {G J K : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel J.Adj] [DecidableRel K.Adj]
    {S R B H Q T : Finset V} {P : Finset (Finset V)} {t : V → Finset V} {m : V → V}
    {a b x u v : V} (w : Witness G H J S) (h : Primary G H B) (bound : ∀ v, G.degree v ≤ 9)
include w h bound

omit [DecidableRel K.Adj] in
theorem critical_cap (v) (hv : v ∈ S) : degIn J S v ≤ 5 :=
  (card_le_card (w.anchors_le v)).trans (w.upper h (bound v) hv)

omit [DecidableRel K.Adj] in
theorem contract_labels (lab : HighLabels J S P) (ore : FiveOreOn J S) :
    ∃ (t : V → Finset V) (m : V → V) (K : SimpleGraph V) (_ : DecidableRel K.Adj)
      (R : Finset V), ProtectedReduction J S P t m K R :=
  lab.contract w.critical ore (w.critical_cap h bound)

omit [DecidableRel K.Adj] in
theorem no_eight_group (lab : HighLabels J S P) (ore : FiveOreOn J S)
    (sub : Q ⊆ S) (size : Q.card = 4) (cl : CliqueOn G Q)
    (high : ∃ a ∈ Q, HighAt J S a)
    (single : ∀ v ∈ S \ Q, degIn G Q v ≤ 1) : False := by
  have cap := w.critical_cap h bound
  have ext (v) (hv : v ∈ S \ Q) : degIn J Q v ≤ 1 := by
    apply le_trans _ (single v hv)
    apply card_le_card
    intro u hu
    exact mem_anchors.mpr ⟨(mem_anchors.mp hu).1,w.edges (mem_anchors.mp hu).2⟩
  apply (lab.low_split w.critical ore cap).no_eight w.critical cap sub size high ext
  have low (u) (hu : u ∈ Q) (v) (hv : v ∈ Q) (ne : u ≠ v) (no : ¬ J.Adj u v) :=
    (w.omitted h (bound _) (sub hu) (sub hv) (cl _ hu _ hv ne) no).1
  intro u hu v hv uv miss
  refine ⟨low _ hu _ hv uv miss,?_⟩
  intro a ha b hb ab no
  have same (c) (hc : c ∈ Q) (i) (hi : i ∈ Q) (j) (hj : j ∈ Q) (ci : c ≠ i) (cj : c ≠ j)
      (e : ¬ J.Adj c i) (f : ¬ J.Adj c j) : i = j := by
    by_contra diff
    exact w.critical.two_omissions w.edges (fun z hz => w.upper h (bound _) hz)
      (sub hc) (sub hi) (sub hj) diff (cl _ hc _ hi ci) (cl _ hc _ hj cj) e f
  apply Sym2.eq_iff.mpr
  by_cases au : a = u
  · subst a
    exact .inl ⟨rfl,same _ hu _ hb _ hv ab uv no miss⟩
  by_cases av : a = v
  · subst a
    exact .inr ⟨rfl,same _ hv _ hb _ hu ab uv.symm no (fun e => miss e.symm)⟩
  have bu : b ≠ u := by
    intro eq
    subst b
    exact av (same _ hu _ ha _ hv ab.symm uv (fun e => no e.symm) miss)
  have bv : b ≠ v := by
    intro eq
    subst b
    exact au (same _ hv _ ha _ hu ab.symm uv.symm (fun e => no e.symm) (fun e => miss e.symm))
  have all : ({a,b,u,v} : Finset V) = Q := by
    apply eq_of_subset_of_card_le
    · exact insert_subset ha (insert_subset hb (insert_subset hu (singleton_subset_iff.mpr hv)))
    · rw [size,card_eq_four.mpr ⟨a,b,u,v,ab,au,av,bu,bv,uv,rfl⟩]
  obtain ⟨z,hz,_,dz⟩ := high
  have := low _ ha _ hb ab no
  have := low _ hb _ ha ab.symm (fun e => no e.symm)
  have := low _ hu _ hv uv miss
  have := low _ hv _ hu uv.symm (fun e => miss e.symm)
  rw [← all,mem_insert,mem_insert,mem_insert,mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl <;> omega

theorem reserve_rows (p : ProtectedReduction J S P t m K R)
    (contact : LoneHighContact J S P) (d : LowTriangle K R T u v)
    (nonempty : (T ∩ protectedSet J S P).Nonempty) :
    let Z := protectedSet J S P
    ∃ a b, ((a = u ∧ b = v) ∨ (a = v ∧ b = u)) ∧
      (∀ x ∈ T ∩ Z, J.Adj (m x) a) ∧
      ((T ∩ Z).card = 1 ∨ (T ∩ Z).card = 2) ∧
      let A := anchors J S a \ (T ∩ Z).image m
      A.card + (T ∩ Z).card = 5 ∧ T \ Z ⊆ A ∧ (A \ (T \ Z)).card = 2 ∧
      ¬ ∃ Q ⊆ A, G.IsNClique 3 Q :=
  p.reserve_rows contact d nonempty w.edges (fun _ hz => w.upper h (bound _) hz)

end BK9.V3.Partition.Witness
