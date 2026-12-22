import Hyper.Split

/-!
# Marks: tight sides of an optimal split (v3 note A-019 §1)

Let `F` be a family that is not 2-colourable, in which every vertex removable for two colours lies
in at most two edges.  Its *mark* `markOf F` is the set of those removable vertices.

* `markOf_hdeg`: every vertex of the mark lies in exactly two edges of `F`.
* `markOf_closed`: every edge of `F` through the mark lies inside the mark.
* `markOf_ordinary`: every such edge has exactly two vertices.

So the mark carries a 2-regular ordinary graph that is not 2-colourable, while deleting any of
its vertices leaves `F` 2-colourable.  The notes call it an ordinary odd cycle; the classification
as a cycle is not needed.
-/

open Finset

namespace BK9.Hyper

variable {V : Type*} [DecidableEq V]

open Classical in
/-- The vertices of `F` removable for two colours. -/
noncomputable def markOf (F : Finset (Finset V)) : Finset V :=
  (verts F).filter fun u => Rem F 2 u

/-- Among three edges through a vertex of degree at most two, two coincide. -/
theorem three_edges {F : Finset (Finset V)} {u : V} (hd : hdeg F u ≤ 2) {e₁ e₂ e₃ : Finset V}
    (h₁ : e₁ ∈ F) (h₂ : e₂ ∈ F) (h₃ : e₃ ∈ F) (u₁ : u ∈ e₁) (u₂ : u ∈ e₂) (u₃ : u ∈ e₃) :
    e₁ = e₂ ∨ e₁ = e₃ ∨ e₂ = e₃ := by
  by_contra hne
  push Not at hne
  have hsub : ({e₁, e₂, e₃} : Finset (Finset V)) ⊆ F.filter fun e => u ∈ e := by
    intro e he
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact mem_filter.mpr ⟨h₁, u₁⟩
    · exact mem_filter.mpr ⟨h₂, u₂⟩
    · exact mem_filter.mpr ⟨h₃, u₃⟩
  have h3 : ({e₁, e₂, e₃} : Finset (Finset V)).card = 3 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simpa using hne.2.2
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨hne.1, hne.2.1⟩
  have := card_le_card hsub
  unfold hdeg at hd
  omega

/-- A two-element set containing `u` is `{u, a}` for some `a ≠ u`. -/
theorem eq_pair_of_card_two {e : Finset V} {u : V} (h : e.card = 2) (hu : u ∈ e) :
    ∃ a, a ≠ u ∧ e = {u, a} := by
  obtain ⟨p, q, hpq, rfl⟩ := card_eq_two.mp h
  rcases mem_insert.mp hu with rfl | hu'
  · exact ⟨q, hpq.symm, rfl⟩
  · rw [mem_singleton] at hu'
    subst hu'
    exact ⟨p, hpq, pair_comm _ _⟩

section Mark

variable {F : Finset (Finset V)}

theorem mem_markOf (hwf : WF F) (hF : ¬ HCol F 2) {u : V} : u ∈ markOf F ↔ Rem F 2 u := by
  simp only [markOf, mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  exact hdeg_pos_iff.mp (lt_of_lt_of_le (by norm_num) (le_hdeg_of_rem hwf hF h))

theorem markOf_hdeg (hwf : WF F) (hF : ¬ HCol F 2) (hopt : ∀ u, Rem F 2 u → hdeg F u ≤ 2)
    {u : V} (hu : u ∈ markOf F) : hdeg F u = 2 :=
  le_antisymm (hopt u ((mem_markOf hwf hF).mp hu))
    (le_hdeg_of_rem hwf hF ((mem_markOf hwf hF).mp hu))

theorem markOf_closed (hwf : WF F) (hF : ¬ HCol F 2) (hopt : ∀ u, Rem F 2 u → hdeg F u ≤ 2)
    {e : Finset V} (he : e ∈ F) {u : V} (hue : u ∈ e) (hu : u ∈ markOf F) : e ⊆ markOf F := by
  intro w hw
  by_cases hwu : w = u
  · exact hwu ▸ hu
  · have hr := (mem_markOf hwf hF).mp hu
    exact (mem_markOf hwf hF).mpr (rem_of_edge hwf hF hr (hopt u hr) he hue hw hwu)

theorem markOf_ordinary (hwf : WF F) (hF : ¬ HCol F 2) (hopt : ∀ u, Rem F 2 u → hdeg F u ≤ 2)
    {e : Finset V} (he : e ∈ F) {u : V} (hue : u ∈ e) (hu : u ∈ markOf F) : e.card = 2 := by
  classical
  let FM : Finset (Finset V) := F.filter fun g => ∃ w ∈ g, w ∈ markOf F
  have hFM : FM ⊆ F := filter_subset _ _
  have hsubM : ∀ g ∈ FM, g ⊆ markOf F := by
    intro g hg
    obtain ⟨hgF, w, hwg, hw⟩ := mem_filter.mp hg
    exact markOf_closed hwf hF hopt hgF hwg hw
  refine ordinary_of_critical (F := FM) (hwf.mono hFM) ?_ ?_ ?_ e (mem_filter.mpr ⟨he, u, hue, hu⟩)
  · intro v
    by_cases hv : v ∈ markOf F
    · exact (hdeg_mono hFM v).trans (markOf_hdeg hwf hF hopt hv).le
    · have : FM.filter (fun g => v ∈ g) = ∅ := by
        rw [filter_eq_empty_iff]
        intro g hg hvg
        exact hv (hsubM g hg hvg)
      unfold hdeg
      rw [this]
      simp
  · intro hc
    obtain ⟨c₁, h11, h12⟩ := hc
    obtain ⟨c₂, h21, h22⟩ := (mem_markOf hwf hF).mp hu
    refine hF ⟨fun v => if v ∈ markOf F then c₁ v else c₂ v, fun v => ?_, fun g hg => ?_⟩
    · by_cases hv : v ∈ markOf F
      · simp only [hv, ite_true]
        exact h11 v
      · simp only [hv, ite_false]
        exact h21 v
    · by_cases hgM : ∃ w ∈ g, w ∈ markOf F
      · have hgFM : g ∈ FM := mem_filter.mpr ⟨hg, hgM⟩
        obtain ⟨a, ha, b, hb, hab⟩ := h12 g hgFM
        refine ⟨a, ha, b, hb, ?_⟩
        simp only [hsubM g hgFM ha, hsubM g hgFM hb, ite_true]
        exact hab
      · push Not at hgM
        have hug : u ∉ g := fun h => hgM u h hu
        obtain ⟨a, ha, b, hb, hab⟩ := h22 g (mem_del.mpr ⟨hg, hug⟩)
        refine ⟨a, ha, b, hb, ?_⟩
        simp only [hgM a ha, hgM b hb, ite_false]
        exact hab
  · intro v hv
    obtain ⟨g, hg, hvg⟩ := mem_verts.mp hv
    have hvM : v ∈ markOf F := hsubM g hg hvg
    refine ((mem_markOf hwf hF).mp hvM).mono ?_
    intro g' hg'
    exact mem_del.mpr ⟨hFM (mem_del.mp hg').1, (mem_del.mp hg').2⟩

/-- The two edges through a vertex of the mark. -/
theorem markOf_pair (hwf : WF F) (hF : ¬ HCol F 2) (hopt : ∀ u, Rem F 2 u → hdeg F u ≤ 2)
    {u : V} (hu : u ∈ markOf F) :
    ∃ a b, a ≠ b ∧ a ≠ u ∧ b ≠ u ∧ a ∈ markOf F ∧ b ∈ markOf F ∧
      ({u, a} : Finset V) ∈ F ∧ ({u, b} : Finset V) ∈ F ∧
      ∀ e ∈ F, u ∈ e → e = {u, a} ∨ e = {u, b} := by
  have h2 := markOf_hdeg hwf hF hopt hu
  obtain ⟨e₁, e₂, hne, heq⟩ := card_eq_two.mp h2
  have hm₁ : e₁ ∈ F.filter fun e => u ∈ e := heq ▸ mem_insert_self _ _
  have hm₂ : e₂ ∈ F.filter fun e => u ∈ e := heq ▸ mem_insert_of_mem (mem_singleton_self _)
  obtain ⟨h₁, u₁⟩ := mem_filter.mp hm₁
  obtain ⟨h₂, u₂⟩ := mem_filter.mp hm₂
  obtain ⟨a, hau, rfl⟩ := eq_pair_of_card_two (markOf_ordinary hwf hF hopt h₁ u₁ hu) u₁
  obtain ⟨b, hbu, rfl⟩ := eq_pair_of_card_two (markOf_ordinary hwf hF hopt h₂ u₂ hu) u₂
  refine ⟨a, b, fun h => hne (h ▸ rfl), hau, hbu,
    markOf_closed hwf hF hopt h₁ u₁ hu (by simp),
    markOf_closed hwf hF hopt h₂ u₂ hu (by simp), h₁, h₂, fun e he hue => ?_⟩
  have : e ∈ F.filter fun e => u ∈ e := mem_filter.mpr ⟨he, hue⟩
  rw [heq] at this
  simpa using this

end Mark

end BK9.Hyper
