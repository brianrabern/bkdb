import OreComposition

/-! # A353 v2 IX §1. Degree excess and projection into the two Ore children -/

namespace BK9.V3.OreJoin
open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] {G F K : SimpleGraph V} {A B S Q : Finset V} {x y : V}
variable (j : OreJoin G S F A K B x y)
include j

section Degree
variable [DecidableRel G.Adj] [DecidableRel F.Adj] [DecidableRel K.Adj]

/-- Each pre-existing degree above four at one of the three affected vertices
costs at least one extra unit in the total excess above degree five. -/
theorem budget_growth (e : FiveOreOn F A) (s : FiveOreOn K (insert x B)) :
    budget F A + budget K (insert x B) +
      (if 4 < degIn F A x then 1 else 0) + (if 4 < degIn F A y then 1 else 0) +
      (if 4 < degIn K (insert x B) x then 1 else 0) ≤ budget G S := by
  have h := j.sum_degrees_join (fun d => d - 5)
  have := j.deg_x
  have := j.deg_y
  have := j.deg_split
  have := e.min_degree x j.hx
  have := e.min_degree y j.hy
  have := s.min_degree x (mem_insert_self ..)
  unfold budget
  split_ifs <;> omega

theorem budget_monotone (e : FiveOreOn F A) (s : FiveOreOn K (insert x B)) :
    budget F A + budget K (insert x B) ≤ budget G S := by
  have := j.budget_growth e s
  omega

/-- Preserving the combined budget forces a two-two split at three lows.
Both endpoints become highs of degree five. -/
theorem zero_growth (e : FiveOreOn F A) (s : FiveOreOn K (insert x B))
    (eq : budget G S = budget F A + budget K (insert x B)) :
    degIn F A x = 4 ∧ degIn F A y = 4 ∧ degIn K (insert x B) x = 4 ∧
      degIn G B x = 2 ∧ degIn G B y = 2 ∧ degIn G S x = 5 ∧ degIn G S y = 5 := by
  have cost := j.budget_growth e s
  have := e.min_degree x j.hx
  have := e.min_degree y j.hy
  have := s.min_degree x (mem_insert_self ..)
  have small : degIn F A x = 4 ∧ degIn F A y = 4 ∧ degIn K (insert x B) x = 4 := by
    split_ifs at cost <;> omega
  have h := j.sum_degrees_join (fun d => d - 5)
  have := j.deg_x
  have := j.deg_y
  have := j.deg_split
  unfold budget at eq
  omega

end Degree

/-- The missing edge forbids a clique meeting both endpoints. -/
theorem avoid_both (cl : CliqueOn G Q) : x ∉ Q ∨ y ∉ Q := by
  by_cases hx : x ∈ Q
  · exact .inr (fun hy => j.missing (cl x hx y hy j.ne))
  · exact .inl hx

theorem edge_projection (cl : CliqueOn G Q) (sub : Q ⊆ A) : CliqueOn F Q := by
  intro u hu v hv ne
  exact (j.edge_child _ (sub hu) _ (sub hv)).mpr (.inl (cl u hu v hv ne))

/-- A clique not contained on the edge side meets that side only at x or y. -/
theorem split_support (sub : Q ⊆ S) (cl : CliqueOn G Q) (other : ¬ Q ⊆ A) :
    ∀ v ∈ Q, v = x ∨ v = y ∨ v ∈ B := by
  obtain ⟨w, hw, wa⟩ := not_subset.mp other
  have wb := (mem_union.mp (j.support ▸ sub hw : w ∈ A ∪ B)).resolve_left wa
  intro v hv
  rcases mem_union.mp (j.support ▸ sub hv : v ∈ A ∪ B) with va | vb
  · have ne : v ≠ w := fun eq => wa (eq ▸ va)
    exact (j.boundary v va w wb (cl v hv w hw ne)).imp_right Or.inl
  · exact .inr (.inr vb)

omit j in
/-- Identify y with x in the split child. -/
def collapse (x y v : V) := if v = y then x else v

/-- The projection to the split child is injective and preserves a clique. -/
theorem split_projection (sub : Q ⊆ S) (cl : CliqueOn G Q) (other : ¬ Q ⊆ A) :
    Q.image (collapse x y) ⊆ insert x B ∧ (Q.image (collapse x y)).card = Q.card ∧
    CliqueOn K (Q.image (collapse x y)) := by
  have support := j.split_support sub cl other
  have avoid := j.avoid_both cl
  have inj : Set.InjOn (collapse x y) Q := by
    intro u hu v hv eq
    unfold collapse at eq
    simp only [mem_coe] at hu hv
    split_ifs at eq <;> grind
  refine ⟨image_subset_iff.mpr ?_, card_image_of_injOn inj, ?_⟩
  · intro v hv
    rcases support v hv with rfl | rfl | h
    · simp [collapse]
    · simp [collapse]
    · unfold collapse
      split
      · exact mem_insert_self ..
      · exact mem_insert_of_mem h
  · intro u hu v hv ne
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hu
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hv
    have adj := cl a ha b hb (fun eq => ne (congrArg _ eq))
    have ux : collapse x y x = x := by simp [collapse]
    have uy : collapse x y y = x := by simp [collapse]
    have idB (v) (h : v ∈ B) : collapse x y v = v := by
      exact ite_eq_right (fun eq : v = y => j.y_out (eq ▸ h))
    rcases support a ha with rfl | rfl | h₁ <;> rcases support b hb with rfl | rfl | h₂
    · exact (ne rfl).elim
    · exact (ne (ux.trans uy.symm)).elim
    · rw [ux, idB b h₂]
      exact (j.split b h₂).mpr (.inl adj)
    · exact (ne (uy.trans ux.symm)).elim
    · exact (ne rfl).elim
    · rw [uy, idB b h₂]
      exact (j.split b h₂).mpr (.inr adj)
    · rw [idB a h₁, ux]
      exact ((j.split a h₁).mpr (.inl adj.symm)).symm
    · rw [idB a h₁, uy]
      exact ((j.split a h₁).mpr (.inr adj.symm)).symm
    · rw [idB a h₁, idB b h₂]
      exact (j.interior a h₁ b h₂).mpr adj

/-- A projected four containing an endpoint must use at least three of the
split vertex's neighbours on the corresponding side. -/
theorem split_part [DecidableRel G.Adj] (sub : Q ⊆ S) (cl : CliqueOn G Q)
    (four : Q.card = 4) (other : ¬ Q ⊆ A) {v : V} (hv : v ∈ Q)
    (endpt : v = x ∨ v = y) : 3 ≤ degIn G B v := by
  have avoid := j.avoid_both cl
  have incl : Q.erase v ⊆ anchors G B v := by
    intro w hw
    obtain ⟨ne, hw⟩ := mem_erase.mp hw
    refine mem_anchors.mpr ⟨?_, cl v hv w hw ne.symm⟩
    have := j.split_support sub cl other w hw
    grind
  have h := card_le_card incl
  rw [card_erase_of_mem hv, four] at h
  exact h

end BK9.V3.OreJoin
