import ReserveGroup

/-! # X §4. Colouring simultaneous ordinary and exceptional cycle requests -/

namespace BK9.V3.Static
open Finset SimpleGraph
variable {V R : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S X Q F : Finset V} {P : Finset (Finset V)} {x y v u : V} {c : V → ℕ}

theorem Omitted.reassign (m : Omitted G S P X x y)
    (col : GroupColour P (S \ ungrouped S P) c) (q : Q ∈ P) (miss : x ∉ Q ∧ y ∉ Q)
    (hu : u ∈ Q) (hv : v ∈ Q) (ne : u ≠ v) :
    ∃ d, GroupColour P (S \ ungrouped S P) d ∧
      (∀ a ∉ Q, d a = c a) ∧ d u = d x ∧ d v = d y := by
  let A := S \ ungrouped S P
  have xa : x ∈ A := m.on_position m.member m.first
  have ya : y ∈ A := m.on_position m.member m.second
  have xy : c x ≠ c y := fun eq => m.ne (col.proper _ xa _ ya
    ((m.group_eq m.member m.first).trans (m.group_eq m.member m.second).symm) eq)
  let f (a) := if a = u then c x else c y
  have fu : f u = c x := ite_eq_left rfl
  have fv : f v = c y := ite_eq_right ne.symm
  have part : GroupColour P {u,v} f := by
    constructor
    · intro a _
      unfold f
      split
      · exact col.bound x xa
      exact col.bound y ya
    intro a ha b hb _ eq
    rw [mem_insert,mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · rfl
    · exact (xy (fu.symm.trans (eq.trans fv))).elim
    · exact (xy (fu.symm.trans (eq.symm.trans fv))).elim
    · rfl
  obtain ⟨g,cg,fixed⟩ := m.colour_extend part (insert_subset hu (singleton_subset_iff.mpr hv))
    (fun _ h => m.on_position q h)
  let d (a) := if a ∈ Q then g a else c a
  have off (a) (ha : a ∉ Q) : d a = c a := ite_eq_right ha
  have onQ (a) (ha : a ∈ Q) : d a = g a := ite_eq_left ha
  refine ⟨d,⟨?_,?_⟩,off,?_,?_⟩
  · intro a ha
    unfold d
    split
    · exact cg.bound a (by assumption)
    exact col.bound a ha
  · intro a ha b hb eq h
    have iff : a ∈ Q ↔ b ∈ Q := by
      have k (z) (hz : z ∈ A) : z ∈ Q ↔ group P z = Q :=
        ⟨m.group_eq q,fun e => e ▸ (m.on_group hz).2⟩
      rw [k _ ha,k _ hb,eq]
    by_cases aq : a ∈ Q
    · rw [onQ _ aq,onQ _ (iff.mp aq)] at h
      exact cg.proper a aq b (iff.mp aq) eq h
    rw [off _ aq,off _ (mt iff.mpr aq)] at h
    exact col.proper a ha b hb eq h
  · rw [onQ _ hu,off _ miss.1,fixed u (by simp),fu]
  rw [onQ _ hv,off _ miss.2,fixed v (by simp),fv]

variable [Finite V] [Finite R] [DecidableEq R]

theorem Omitted.marked (m : Omitted G S P X x y) (B : R → Finset V) (M : Finset R)
    (small : M.card ≤ 2) (pair : ∀ i ∈ M, (B i).card = 2)
    (off : ∀ i ∈ M, ∀ v ∈ B i, v ∉ X) (size : ∀ i, (B i).card ≤ 3)
    (sub : ∀ i, B i ⊆ highs G S) (dis : Pairwise fun i j => Disjoint (B i) (B j)) :
    ∃ c, GroupColour P (S \ ungrouped S P) c ∧
      (∀ i ∉ M, Set.InjOn c ↑(B i)) ∧ ∀ i ∈ M, ∃ v ∈ B i, c v = c x ∨ c v = c y := by
  let A := S \ ungrouped S P
  let E (i) := if i ∈ M then ∅ else B i
  have es (i) : E i ⊆ B i := by unfold E;split <;> simp
  have form (W : Finset V) (ws : W ⊆ M.biUnion B) (inj : Set.InjOn (group P) ↑W) :
      ∃ c, GroupColour P A c ∧ (∀ i ∉ M, Set.InjOn c ↑(B i)) ∧ ∀ v ∈ W, c v = c x := by
    have inside : insert x W ⊆ A := by
      apply insert_subset (m.on_position m.member m.first)
      intro a ha
      obtain ⟨i,_,h⟩ := mem_biUnion.mp (ws ha)
      exact m.high_position (sub i h)
    have diff (a) (ha : a ∈ W) : group P x ≠ group P a := by
      obtain ⟨i,im,h⟩ := mem_biUnion.mp (ws ha)
      intro eq
      rw [m.group_eq m.member m.first] at eq
      exact off i im a h (eq.symm ▸ m.high_self (sub i h))
    have distinct : Set.InjOn (group P) ↑(insert x W) := by
      intro a ha b hb eq
      rcases mem_insert.mp ha with rfl | k <;> rcases mem_insert.mp hb with rfl | h
      · rfl
      · exact (diff _ h eq).elim
      · exact (diff _ k eq.symm).elim
      · exact inj k h eq
    have reserved (v) (hv : v ∈ insert x W) (i) : v ∉ E i := by
      intro ve
      have vb := es i ve
      rcases mem_insert.mp hv with eq | vw
      · subst v
        exact disjoint_left.mp StaticCore.high_low (sub i vb) (m.deficient (mem_insert_self ..)).1
      obtain ⟨j,jm,vj⟩ := mem_biUnion.mp (ws vw)
      by_cases eq : i = j
      · subst j
        rw [show E i = ∅ from ite_eq_left jm] at ve
        exact notMem_empty _ ve
      exact disjoint_left.mp (dis eq) vb vj
    obtain ⟨c,col,fixed,good⟩ := m.coloured_sets E
      (fun i => (card_le_card (es i)).trans (size i)) (fun i => (es i).trans (sub i))
      (fun i j ne => (dis ne).mono (es i) (es j)) inside distinct reserved
    exact ⟨c,col,fun i no => (show E i = B i from ite_eq_right no) ▸ good i,
      fun v hv => (fixed v (mem_insert_of_mem hv)).trans (fixed x (mem_insert_self ..)).symm⟩
  rcases reserve_groups M B (group P) small pair with ⟨W,ws,inj,hit⟩ | ⟨i,j,ne,eq,Q,all⟩
  · obtain ⟨c,col,good,same⟩ := form W ws inj
    refine ⟨c,col,good,?_⟩
    intro i hi
    obtain ⟨v,vb,vw⟩ := hit i hi
    exact ⟨v,vb,.inl (same v vw)⟩
  have hi : i ∈ M := by simp [eq]
  have hj : j ∈ M := by simp [eq]
  have union : B i ∪ B j ⊆ Q := by
    intro z hz
    exact all _ hz ▸ m.high_self (union_subset (sub i) (sub j) hz)
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (B i).card by rw [pair i hi];decide)
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (B j).card by rw [pair j hj];decide)
  have uq := union (mem_union_left _ hu)
  have vq := union (mem_union_right _ hv)
  have q : Q ∈ P := all u (mem_union_left _ hu) ▸ m.group_mem (sub i hu)
  have other : Q ≠ X := fun h => off i hi u hu (h ▸ uq)
  have miss := m.disjoint _ q _ m.member other
  have uv : u ≠ v := fun h => disjoint_left.mp (dis ne) (h ▸ hu) hv
  have full := eq_of_subset_of_card_le union (by
    rw [card_union_of_disjoint (dis ne),pair i hi,pair j hj,m.four q])
  obtain ⟨c,col,good,_⟩ := form ∅ (empty_subset _) (by simp)
  obtain ⟨d,cd,keep,dx,dy⟩ := m.reassign col q
    ⟨disjoint_right.mp miss m.first,disjoint_right.mp miss m.second⟩ uq vq uv
  refine ⟨d,cd,?_,?_⟩
  · intro r no
    have outside (z) (hz : z ∈ B r) : z ∉ Q := by
      rw [← full]
      exact disjoint_left.mp (disjoint_union_right.mpr
        ⟨dis (show r ≠ i from fun h => no (h.symm ▸ hi)),
        dis (show r ≠ j from fun h => no (h.symm ▸ hj))⟩) hz
    intro a ha b hb h
    rw [keep a (outside a ha),keep b (outside b hb)] at h
    exact good r no ha hb h
  intro r hr
  rw [eq,mem_insert,mem_singleton] at hr
  rcases hr with rfl | rfl
  · exact ⟨u,hu,.inl dx⟩
  exact ⟨v,hv,.inr dy⟩

end BK9.V3.Static
