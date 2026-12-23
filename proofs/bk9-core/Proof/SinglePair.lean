import ContactPairs

/-! # IX §4. A common pair forces a triangle with two seven highs -/

namespace BK9.V3
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] [Finite V] {G : SimpleGraph V}
variable [DecidableRel G.Adj] {S C A Q : Finset V} {P : Finset (Finset V)} {x y v : V}

omit [Finite V] in
theorem CriticalOn.undominated (h : CriticalOn G S) (hx : x ∈ S) (hy : y ∈ S)
    (ne : x ≠ y) : ¬ anchors G S x ⊆ anchors G S y := by
  intro sub
  obtain ⟨c,b,ok⟩ := h.vertex x hx
  let f (u) := if u = x then y else u
  have inside (u) (hu : u ∈ S) : f u ∈ S.erase x := by
    unfold f
    split
    · exact mem_erase.mpr ⟨ne.symm,hy⟩
    · exact mem_erase.mpr ⟨by assumption,hu⟩
  apply h.bad
  refine ⟨c ∘ f,fun u hu => b _ (inside _ hu),?_⟩
  intro u hu v hv e
  apply ok _ (inside _ hu) _ (inside _ hv)
  unfold f
  split_ifs with a b
  · exact (e.ne (a.trans b.symm)).elim
  · subst u
    exact (mem_anchors.mp (sub (mem_anchors.mpr ⟨hv,e⟩))).2
  · subst v
    exact (mem_anchors.mp (sub (mem_anchors.mpr ⟨hu,e.symm⟩))).2.symm
  · exact e

namespace Static.CycleData
variable (p : CycleData G S P C)
include p

omit [Finite V] in
theorem triangle_clique (size : C.card = 3) : CliqueOn G C := by
  intro u hu v hv ne
  have eq : anchors G C u = C.erase u := by
    apply eq_of_subset_of_card_le
    · intro w hw
      obtain ⟨wc,e⟩ := mem_anchors.mp hw
      exact mem_erase.mpr ⟨e.ne.symm,wc⟩
    · rw [card_erase_of_mem hu,size]
      exact (p.regular _ hu).ge
  have k : v ∈ anchors G C u := by rw [eq];exact mem_erase.mpr ⟨ne.symm,hv⟩
  exact (mem_anchors.mp k).2

omit [Finite V] in
theorem common_triangle (a : A ∈ pairs G S C) (same : ∀ B ∈ pairs G S C, B = A) :
    C.card = 3 ∧ ∀ w ∈ A, ∀ v ∈ C, G.Adj w v := by
  have all (w) (hw : w ∈ A) (v) (hv : v ∈ C) : G.Adj w v := by
    have eq := same _ (mem_image_of_mem (anchors G (S \ C)) hv)
    have k : w ∈ anchors G (S \ C) v := eq.symm ▸ hw
    exact (mem_anchors.mp k).2.symm
  obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp (p.pair_size a)
  have sub (w) (hw : w ∈ ({i,j} : Finset V)) : C ⊆ anchors G S w :=
    fun v hv => mem_anchors.mpr ⟨p.sub hv,all w hw v hv⟩
  have hi := (mem_filter.mp (p.high (pair_touches a (mem_insert_self ..)))).1
  have hj := (mem_filter.mp (p.high (pair_touches a (mem_insert_of_mem (mem_singleton_self _))))).1
  have lt : C.card < 5 := by
    by_contra! ge
    have eq : C = anchors G S i := eq_of_subset_of_card_le (sub _ (by simp))
      ((p.data.cap _ hi).trans ge)
    apply p.data.critical.undominated hi hj ne
    rw [← eq]
    exact sub j (by simp)
  obtain ⟨lo,k,odd⟩ := p.odd
  exact ⟨by omega,all⟩

theorem common_seven (a : A ∈ pairs G S C) (same : ∀ B ∈ pairs G S C, B = A) :
    C.card = 3 ∧ A ⊆ sevenHighs G S P ∧
      ∀ v ∈ C, anchors G (S \ C) v = A := by
  obtain ⟨size,all⟩ := p.common_triangle a same
  have tips : ∃ x y, LowTriangle G S C x y := by
    obtain ⟨i,j,ne,eq⟩ := card_eq_two.mp (p.pair_size a)
    have ia : i ∈ A := by simp [eq]
    have ja : j ∈ A := by simp [eq]
    have hi := p.high (pair_touches a ia)
    have hj := p.high (pair_touches a ja)
    have is := (mem_filter.mp hi).1
    have js := (mem_filter.mp hj).1
    have cl := p.triangle_clique size
    refine ⟨i,j,size,p.comp.sub,cl,is,js,ne,?_,all i ia,all j ja⟩
    intro e
    have ic := (mem_sdiff.mp (mem_touching.mp (pair_touches a ia)).1).2
    have jc := (mem_sdiff.mp (mem_touching.mp (pair_touches a ja)).1).2
    have five : (insert i (insert j C)).card = 5 := by
      rw [card_insert_of_notMem (by simp [ne,ic]),card_insert_of_notMem jc,size]
    have adj (v) (hv : v ∈ insert j C) : G.Adj i v :=
      (mem_insert.mp hv).elim (fun k => k.symm ▸ e) (all i ia v)
    exact p.data.critical.no_high_five (insert_subset is (insert_subset js p.sub))
      five (extend_clique (extend_clique cl (all j ja)) adj)
      (mem_insert_self ..) (mem_filter.mp hi).2.ge
  have zero : (smallHighs G S P).card = 0 := by
    obtain ⟨u,v,h⟩ := tips
    by_contra no
    exact p.notips (Nat.pos_of_ne_zero no) _ _ _ h
  refine ⟨size,?_,fun _ h => same _ (mem_image_of_mem _ h)⟩
  intro w hw
  have hi := p.high (pair_touches a hw)
  refine mem_filter.mpr ⟨hi,?_⟩
  have q := p.data.group_mem hi
  have gt : 2 < (group P w).card := by
    by_contra! small
    have := card_pos.mpr (show (smallHighs G S P).Nonempty from
      ⟨w,mem_filter.mpr ⟨hi,small⟩⟩)
    omega
  have := p.data.size _ q
  by_contra ne
  have four : (group P w).card = 4 := by omega
  have sub : C ⊆ anchors (exterior G P) S w :=
    fun v hv => mem_anchors.mpr
      ⟨p.sub hv,all w hw v hv,p.no_eight_low hv (mem_filter.mpr ⟨q,four⟩)⟩
  have le : C.card ≤ degIn (exterior G P) S w := card_le_card sub
  rw [p.data.exterior_degree hi,charge,ite_eq_left hi,four,size] at le
  omega

end Static.CycleData
end BK9.V3
