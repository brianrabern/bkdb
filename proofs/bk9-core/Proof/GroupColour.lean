import PureEights

/-! # X §3. Independent prescribed colourings inside groups -/

namespace BK9.V3
open Finset SimpleGraph Static
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S C A B X Q : Finset V} {P : Finset (Finset V)} {u v : V}

namespace Static

structure GroupColour (P : Finset (Finset V)) (A : Finset V) (c : V → ℕ) : Prop where
  bound : ∀ v ∈ A, c v < 4
  proper : ∀ u ∈ A, ∀ v ∈ A, group P u = group P v → c u = c v → u = v

theorem GroupColour.restrict {c : V → ℕ} (col : GroupColour P A c) (sub : B ⊆ A) :
    GroupColour P B c :=
  ⟨fun v hv => col.bound v (sub hv),fun u hu v hv => col.proper u (sub hu) v (sub hv)⟩

end Static

namespace StaticCore
variable (m : StaticCore G S P)
include m

theorem high_edge (hu : u ∈ highs G S) (hv : v ∈ highs G S) (e : G.Adj u v) :
    group P u = group P v :=
  (m.group_eq (m.group_mem hu) (m.separate u hu v hv e)).symm

theorem colour_high {c : V → ℕ} (col : GroupColour P (highs G S) c) :
    FourOn G (S \ lowPart G 4 S) c := by
  have eq : S \ lowPart G 4 S = highs G S := by
    ext v
    simp only [mem_sdiff,highs,lowPart,mem_filter]
    have h (k : v ∈ S) := m.cap v k
    have i (k : v ∈ S) := m.critical.min_degree k
    by_cases k : v ∈ S
    · simp only [k,true_and]
      have := h k
      have := i k
      omega
    · simp [k]
  rw [eq]
  exact ⟨col.bound,fun u hu v hv e k => e.ne (col.proper u hu v hv (m.high_edge hu hv e) k)⟩

theorem colour_extend {c : V → ℕ} (col : GroupColour P A c) (inside : A ⊆ X)
    (sub : X ⊆ S \ ungrouped S P) :
    ∃ d, GroupColour P X d ∧ ∀ v ∈ A, d v = c v := by
  suffices more : ∀ Y ⊆ X, ∃ d, GroupColour P (Y ∪ A) d ∧ ∀ v ∈ A, d v = c v by
    simpa [union_eq_left.mpr inside] using more X Subset.rfl
  intro Y
  induction Y using Finset.induction_on with
  | empty => simpa using (fun _ : (∅ : Finset V) ⊆ X =>
      (show ∃ d, GroupColour P A d ∧ ∀ v ∈ A, d v = c v from ⟨c,col,fun _ _ => rfl⟩))
  | @insert v Y no ih =>
    intro yx
    obtain ⟨vx,ys⟩ := insert_subset_iff.mp yx
    obtain ⟨d,ok,agree⟩ := ih ys
    rw [insert_union]
    by_cases active : v ∈ Y ∪ A
    · rw [insert_eq_of_mem active]
      exact ⟨d,ok,agree⟩
    let F := (Y ∪ A).filter fun u => group P u = group P v
    have fs : F ⊆ (group P v).erase v := by
      intro u hu
      obtain ⟨ua,eq⟩ := mem_filter.mp hu
      exact mem_erase.mpr ⟨fun h => active (h ▸ ua),
        eq ▸ (m.on_group (sub (union_subset ys inside ua))).2⟩
    obtain ⟨q,vq⟩ := m.on_group (sub vx)
    have small : (F.image d).card < (range 4).card := by
      have := card_image_le (s := F) (f := d)
      have le := card_le_card fs
      rw [card_erase_of_mem vq] at le
      rw [card_range]
      have := m.size _ q
      omega
    obtain ⟨a,ha,k⟩ := exists_mem_notMem_of_card_lt_card small
    let f (u : V) := if u = v then a else d u
    have off (u) (hu : u ∈ Y ∪ A) : f u = d u := ite_eq_right (fun h : u = v => active (h ▸ hu))
    have diff (u) (hu : u ∈ Y ∪ A) (eq : group P u = group P v) : f u ≠ f v := by
      rw [off u hu,show f v = a from ite_eq_left rfl]
      intro h
      exact k (mem_image.mpr ⟨u,mem_filter.mpr ⟨hu,eq⟩,h⟩)
    refine ⟨f,⟨?_,?_⟩,fun u hu => (off u (mem_union_right _ hu)).trans (agree u hu)⟩
    · intro u hu
      rcases mem_insert.mp hu with rfl | old
      · simpa [f] using mem_range.mp ha
      rw [off _ old]
      exact ok.bound _ old
    intro u hu w hw eq h
    rcases mem_insert.mp hu with rfl | old
    · rcases mem_insert.mp hw with rfl | old
      · rfl
      · exact False.elim (diff _ old eq.symm h.symm)
    rcases mem_insert.mp hw with rfl | prev
    · exact False.elim (diff _ old eq h)
    rw [off _ old,off _ prev] at h
    exact ok.proper _ old _ prev eq h

theorem prescribe_two (a : A ⊆ S \ ungrouped S P) (b : B ⊆ S \ ungrouped S P)
    (dis : Disjoint A B) (ia : Set.InjOn (group P) ↑A) (ib : Set.InjOn (group P) ↑B) :
    ∃ c, GroupColour P (S \ ungrouped S P) c ∧
      (∀ v ∈ A, c v = 0) ∧ (∀ v ∈ B, c v = 1) := by
  let f (v : V) := if v ∈ A then 0 else 1
  have fa (v) (hv : v ∈ A) : f v = 0 := ite_eq_left hv
  have fb (v) (hv : v ∈ B) : f v = 1 := ite_eq_right (disjoint_right.mp dis hv)
  have col : GroupColour P (A ∪ B) f := by
    refine ⟨fun v _ => by unfold f;split <;> decide,?_⟩
    intro u hu v hv eq h
    rcases mem_union.mp hu with ua | ub <;> rcases mem_union.mp hv with va | vb
    · exact ia ua va eq
    · rw [fa u ua,fb v vb] at h
      omega
    · rw [fb u ub,fa v va] at h
      omega
    · exact ib ub vb eq
  obtain ⟨c,h,eq⟩ := m.colour_extend col (union_subset a b) Subset.rfl
  exact ⟨c,h,fun v hv => (eq v (mem_union_left _ hv)).trans (fa v hv),
    fun v hv => (eq v (mem_union_right _ hv)).trans (fb v hv)⟩

end StaticCore

namespace Static.Eights

theorem different (m : Eights G S P) (hv : v ∈ ungrouped S P) :
    Set.InjOn (group P) ↑(anchors G (highs G S) v) := by
  intro u hu w hw eq
  obtain ⟨hi,e⟩ := mem_anchors.mp hu
  obtain ⟨hi',e'⟩ := mem_anchors.mp hw
  have q := m.group_mem hi
  have one := m.single _ q (m.four _ q) v (mem_sdiff.mpr ⟨(mem_filter.mp hv).1,ungrouped_out hv q⟩)
  exact card_le_one.mp one u (mem_anchors.mpr ⟨m.high_self hi,e⟩) w
    (mem_anchors.mpr ⟨eq.symm ▸ m.high_self hi',e'⟩)

end Static.Eights
end BK9.V3
