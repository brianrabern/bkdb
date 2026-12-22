import SmallExterior

/-! # XI. Copying an exterior high colour while keeping earlier prescriptions -/

namespace BK9.V3
open Finset SimpleGraph Static GallaiForest
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S Q A F : Finset V} {P : Finset (Finset V)} {x y v u : V} {c : V → ℕ}

namespace Static

def Repeat (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (c : V → ℕ) (v : V) := ¬ Set.InjOn c ↑(anchors G (highs G S) v)

omit [DecidableEq V] in
theorem repeated (xh : x ∈ highs G S) (yh : y ∈ highs G S) (ex : G.Adj v x)
    (ey : G.Adj v y) (ne : x ≠ y) (eq : c x = c y) : Repeat G S c v :=
  fun inj => ne (inj (mem_anchors.mpr ⟨xh,ex⟩) (mem_anchors.mpr ⟨yh,ey⟩) eq)

theorem GroupColour.update (col : GroupColour P A c) {a : ℕ} (small : a < 4)
    (free : ∀ z ∈ A, group P z = group P x → z ≠ x → c z ≠ a) :
    GroupColour P A (Function.update c x a) := by
  constructor
  · intro v hv
    by_cases k : v = x
    · rw [k,Function.update_self];exact small
    rw [Function.update_of_ne k];exact col.bound v hv
  intro v hv w hw eq h
  by_cases vx : v = x
  · subst v
    by_contra ne
    rw [Function.update_self,Function.update_of_ne (Ne.symm ne)] at h
    exact free _ hw eq.symm (Ne.symm ne) h.symm
  by_cases wx : w = x
  · subst w
    rw [Function.update_of_ne vx,Function.update_self] at h
    exact False.elim (free _ hv eq vx h)
  rw [Function.update_of_ne vx,Function.update_of_ne wx] at h
  exact col.proper _ hv _ hw eq h

end Static

namespace StaticCore
variable (m : StaticCore G S P)
include m

theorem copies (lo : v ∈ lowPart G 4 S) (xh : x ∈ highs G S) (xq : x ∈ group P v)
    (yh : y ∈ highs G S) (edge : (exterior G P).Adj v y) (eq : c x = c y) :
    Repeat G S c v := by
  have vx : v ≠ x := fun e => disjoint_left.mp StaticCore.high_low (e.symm ▸ xh) lo
  have adj := m.star _ (m.group_mem xh) _ (m.high_self xh) xh v (same_group.mp xq) vx.symm
  exact repeated xh yh adj.symm edge.1 (fun e => edge.2 (e ▸ xq)) eq

theorem copy_input (col : GroupColour P (highs G S) c)
    (lo : v ∈ lowPart G 4 S) (xh : x ∈ highs G S) (xq : x ∈ group P v)
    (yh : y ∈ highs G S) (edge : (exterior G P).Adj v y) :
    ∃ d, GroupColour P (highs G S) d ∧ (∀ a, a ≠ x → d a = c a) ∧ Repeat G S d v := by
  by_cases used : ∃ z ∈ highs G S, z ∈ group P v ∧ c z = c y
  · obtain ⟨z,zh,zq,eq⟩ := used
    exact ⟨c,col,fun _ _ => rfl,m.copies lo zh zq yh edge eq⟩
  have eq : group P v = group P x := m.group_eq (m.group_mem xh) (same_group.mp xq)
  have fresh (z) (zh : z ∈ highs G S) (same : group P z = group P x)
      (_ : z ≠ x) : c z ≠ c y := fun h =>
    used ⟨z,zh,(same.trans eq.symm) ▸ m.high_self zh,h⟩
  have ne : y ≠ x := fun e => edge.2 (e.symm ▸ xq)
  exact ⟨Function.update c x (c y),col.update (x := x) (col.bound _ yh) fresh,
    fun a h => Function.update_of_ne h _ _,m.copies lo xh xq yh edge
      (by rw [Function.update_self,Function.update_of_ne ne])⟩

theorem repeat_finish (col : GroupColour P (highs G S) c)
    (all : ∀ v ∈ lowPart G 4 S, ∃ u ∈ lowPart G 4 S, Repeat G S c u ∧
      Reach G (lowPart G 4 S) v u) : False := by
  apply m.critical.bad
  apply (m.colour_high col).extend_repeats Subset.rfl
  rw [m.outside]
  exact all

theorem same_group_edge (hu : u ∈ highs G S) (hv : v ∈ highs G S)
    (eq : group P u = group P v) (ne : u ≠ v) : G.Adj u v :=
  m.star _ (m.group_mem hu) _ (m.high_self hu) hu _ (eq.symm ▸ m.high_self hv) ne

theorem prescribe_zero (sub : F ⊆ highs G S) (inj : Set.InjOn (group P) ↑F) :
    ∃ c, GroupColour P (highs G S) c ∧ ∀ v ∈ F, c v = 0 := by
  obtain ⟨c,col,zero,_⟩ := m.prescribe_two (fun _ h => m.high_position (sub h))
    (empty_subset _) (disjoint_empty_right _) inj (by simp)
  exact ⟨c,col.restrict (fun _ h => m.high_position h),zero⟩

theorem prescribe_pair (xh : x ∈ highs G S) (yh : y ∈ highs G S)
    (diff : group P x ≠ group P y) :
    ∃ c, GroupColour P (highs G S) c ∧ c x = c y := by
  have inj : Set.InjOn (group P) ↑({x,y} : Finset V) := by
    intro a ha b hb eq
    simp only [mem_coe,mem_insert,mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      first | rfl | contradiction | exact (diff eq.symm).elim
  obtain ⟨c,col,same⟩ := m.prescribe_zero (insert_subset xh (singleton_subset_iff.mpr yh)) inj
  exact ⟨c,col,(same x (mem_insert_self ..)).trans (same y (mem_insert_of_mem (mem_singleton_self _))).symm⟩

end StaticCore
end BK9.V3
