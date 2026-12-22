import OmittedRows

/-! # X §4. Reserving contacts on at most two exceptional components -/

namespace BK9.V3.Static
open Finset SimpleGraph Requests
variable {V R L : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S X Q F : Finset V} {P : Finset (Finset V)} {x y v u : V}

theorem reserve_groups [DecidableEq R] (M : Finset R) (B : R → Finset V) (left : V → L)
    (few : M.card ≤ 2) (pair : ∀ i ∈ M, (B i).card = 2) :
    (∃ W ⊆ M.biUnion B, Set.InjOn left ↑W ∧ ∀ i ∈ M, ∃ v ∈ B i, v ∈ W) ∨
      (∃ i j, i ≠ j ∧ M = {i,j} ∧ ∃ l, ∀ v ∈ B i ∪ B j, left v = l) := by
  classical
  have some (i) (hi : i ∈ M) : (B i).Nonempty := card_pos.mp (by rw [pair i hi];decide)
  by_cases empty : M.card = 0
  · rw [card_eq_zero.mp empty]
    exact .inl ⟨∅,empty_subset _,by simp,by simp⟩
  by_cases one : M.card = 1
  · obtain ⟨i,rfl⟩ := card_eq_one.mp one
    obtain ⟨v,hv⟩ := some i (mem_singleton_self _)
    left
    refine ⟨{v},singleton_subset_iff.mpr (mem_biUnion.mpr ⟨i,mem_singleton_self _,hv⟩),
      by simp,?_⟩
    intro j hj
    rw [mem_singleton] at hj
    exact ⟨v,hj.symm ▸ hv,mem_singleton_self _⟩
  obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp (show M.card = 2 by omega)
  have hi : i ∈ ({i,j} : Finset R) := mem_insert_self ..
  have hj : j ∈ ({i,j} : Finset R) := mem_insert_of_mem (mem_singleton_self _)
  by_cases diff : ∃ u ∈ B i, ∃ v ∈ B j, left u ≠ left v
  · obtain ⟨u,hu,v,hv,k⟩ := diff
    left
    refine ⟨{u,v},insert_subset (mem_biUnion.mpr ⟨i,hi,hu⟩)
      (singleton_subset_iff.mpr (mem_biUnion.mpr ⟨j,hj,hv⟩)),?_,?_⟩
    · intro a ha b hb eq
      simp only [mem_coe,mem_insert,mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        first | rfl | contradiction | exact (k eq.symm).elim
    intro r hr
    rw [mem_insert,mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact ⟨u,hu,by simp⟩
    · exact ⟨v,hv,by simp⟩
  push Not at diff
  obtain ⟨u,hu⟩ := some i hi
  obtain ⟨v,hv⟩ := some j hj
  refine .inr ⟨i,j,ne,rfl,left u,?_⟩
  intro z hz
  rcases mem_union.mp hz with zi | zj
  · exact (diff z zi v hv).trans (diff u hu v hv).symm
  exact (diff u hu z zj).symm

namespace Omitted
variable [Finite V] [Finite R] [DecidableEq R] (m : Omitted G S P X x y)
include m

theorem coloured_sets (B : R → Finset V) (size : ∀ i, (B i).card ≤ 3)
    (sub : ∀ i, B i ⊆ highs G S) (dis : Pairwise fun i j => Disjoint (B i) (B j))
    (positions : F ⊆ S \ ungrouped S P) (distinct : Set.InjOn (group P) ↑F)
    (reserved : ∀ v ∈ F, ∀ i, v ∉ B i) :
    ∃ c, GroupColour P (S \ ungrouped S P) c ∧ (∀ v ∈ F, c v = 3) ∧
      ∀ i, Set.InjOn c ↑(B i) := by
  classical
  let A := S \ ungrouped S P
  let left (v : V) : (↑P : Set (Finset V)) :=
    if h : v ∈ A then ⟨group P v,(m.on_group h).1⟩ else ⟨X,m.member⟩
  have good (v) (hv : v ∈ A) : (left v).val = group P v := by
    unfold left
    rw [dite_eq_left hv]
  have four (l) : edgeDegree A left l = 4 := by
    have eq : (A.filter fun v => left v = l) = l.val := by
      ext v
      rw [mem_filter]
      constructor
      · rintro ⟨va,h⟩
        have k := congrArg Subtype.val h
        rw [good v va] at k
        exact k ▸ (m.on_group va).2
      · intro vl
        have va := m.on_position l.property vl
        exact ⟨va,Subtype.ext ((good v va).trans (m.group_eq l.property vl))⟩
    rw [edgeDegree,eq,m.four l.property]
  obtain ⟨f,three,hit,free⟩ := private_leaves A B size dis
  have inj : Set.InjOn left ↑F := by
    intro u hu v hv eq
    apply distinct hu hv
    rw [← good u (positions hu),← good v (positions hv),eq]
  have leaf (v) (hv : v ∈ F) : edgeDegree A f (f v) = 1 := by
    apply card_eq_one.mpr
    refine ⟨v,?_⟩
    ext u
    rw [mem_filter,mem_singleton]
    exact ⟨fun h => private_endpoint hit free (reserved _ hv) u h.1 h.2,
      fun eq => eq.symm ▸ (show v ∈ A ∧ f v = f v from ⟨positions hv,rfl⟩)⟩
  obtain ⟨c,col,fixed,_⟩ := prescribed_four_colouring A left f F four three positions inj leaf
  refine ⟨c,⟨col.bound,?_⟩,fixed,?_⟩
  · intro u hu v hv eq same
    exact col.unique u hu v hv same (.inl (Subtype.ext
      ((good _ hu).trans (eq.trans (good _ hv).symm))))
  intro i u hu v hv eq
  exact col.unique u (m.high_position (sub i hu)) v (m.high_position (sub i hv)) eq
    (.inr ((hit i u hu).trans (hit i v hv).symm))

end Omitted
end BK9.V3.Static
