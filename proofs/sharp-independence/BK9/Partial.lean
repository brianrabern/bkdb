import BK9.Transversal

/-! # Missing at most one class

Merge two missed classes of a largest partial transversal. The distinguished-class
domination lemma sees the merged class, so expanding it saves two dominators.
-/
namespace BK9
open Finset

variable {ι V : Type*} [DecidableEq ι] [DecidableEq V] [Nonempty V]

theorem partial_or_dominated (I : Finset ι) (C : ι → Finset V) (E : Finset (Sym2 V))
    (dis : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (C i) (C j))
    (cross : ∀ i ∈ I, ∀ a ∈ C i, ∀ b ∈ C i, s(a, b) ∉ E) :
    (∃ J ⊆ I, I.card ≤ J.card + 1 ∧ ∃ f, Transversal J C E f) ∨
    ∃ S ⊆ I, 2 ≤ S.card ∧ ∃ Y ⊆ S.biUnion C, Y.card + 4 ≤ 2 * S.card ∧
      ∀ i ∈ S, ∀ u ∈ C i, ∃ y ∈ Y, s(u,y) ∈ E := by
  classical
  let F := I.powerset.filter fun J => ∃ f, Transversal J C E f
  obtain ⟨J,hJ,maxJ⟩ := F.exists_max_image card
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),fun _ => Classical.arbitrary V,
      by simp, by simp⟩⟩
  obtain ⟨sub, f, hf⟩ := mem_filter.mp hJ
  have ji := mem_powerset.mp sub
  by_cases ok : I.card ≤ J.card + 1
  · exact .inl ⟨J,ji,ok,f,hf⟩
  right
  have many : 1 < (I \ J).card := by rw [card_sdiff_of_subset ji]; omega
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (I \ J).card by omega)
  obtain ⟨j,hj,ne⟩ := exists_mem_ne many i
  obtain ⟨hi,ni⟩ := mem_sdiff.mp hi
  obtain ⟨hj,nj⟩ := mem_sdiff.mp hj
  let M := C i ∪ C j
  let B := fun k => if k = i then M else C k
  let E' := E.filter fun e => ¬ ∀ x ∈ e, x ∈ M
  have bm : B i = M := by simp [B]
  have bk : ∀ k ∈ J, B k = C k := fun k hk => by simp [B, show k ≠ i from fun h => ni (h ▸ hk)]
  have sep : ∀ k ∈ J, Disjoint M (C k) := fun k hk => disjoint_union_left.mpr
    ⟨dis i hi k (ji hk) (fun h => ni (h ▸ hk)),dis j hj k (ji hk) (fun h => nj (h ▸ hk))⟩
  have ds : ∀ a ∈ insert i J, ∀ b ∈ insert i J, a ≠ b → Disjoint (B a) (B b) := by
    intro a ha b hb ab
    rcases mem_insert.mp ha with rfl | haJ <;> rcases mem_insert.mp hb with rfl | hbJ
    · exact (ab rfl).elim
    · rw [bm,bk _ hbJ]; exact sep _ hbJ
    · rw [bm,bk _ haJ]; exact (sep _ haJ).symm
    · rw [bk _ haJ,bk _ hbJ]; exact dis a (ji haJ) b (ji hbJ) ab
  have cr : ∀ k ∈ insert i J, ∀ x ∈ B k, ∀ y ∈ B k, s(x,y) ∉ E' := by
    intro k hk x hx y hy h
    rcases mem_insert.mp hk with rfl | hk
    · rw [bm] at hx hy
      apply (mem_filter.mp h).2
      intro z hz
      rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
    · rw [bk _ hk] at hx hy
      exact cross k (ji hk) x hx y hy (mem_filter.mp h).1
  have bad : ¬ ∃ t, Transversal (insert i J) B E' t := by
    rintro ⟨t,ht⟩
    have new : ∀ k ∈ I, k ∉ J → t i ∈ C k → False := by
      intro k hk nk tk
      let a := fun u => if u = k then i else u
      have ha : ∀ u ∈ insert k J, a u ∈ insert i J ∧ t (a u) ∈ C u := by
        intro u hu
        rcases mem_insert.mp hu with rfl | hu
        · simpa [a] using tk
        · have h := ht.1 u (mem_insert_of_mem hu)
          rw [bk u hu] at h
          have au : a u = u := by simp [a, show u ≠ k from fun e => nk (e ▸ hu)]
          rw [au]; exact ⟨mem_insert_of_mem hu,h⟩
      have big := maxJ (insert k J) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hk ji),
        t ∘ a,fun u hu => (ha u hu).2,by
          intro u hu v hv h
          apply ht.2 _ (ha u hu).1 _ (ha v hv).1
          refine mem_filter.mpr ⟨h,fun both => ?_⟩
          have eq : ∀ z ∈ insert k J, t (a z) ∈ M → z = k := by
            intro z hz zm
            rcases mem_insert.mp hz with e | hz
            · exact e
            · exact (Finset.disjoint_left.mp (sep z hz) zm (ha z (mem_insert_of_mem hz)).2).elim
          have eu := eq u hu (both _ (Sym2.mem_mk_left _ _))
          have ev := eq v hv (both _ (Sym2.mem_mk_right _ _))
          rw [eu,ev] at h
          exact cross k hk _ (ha k (mem_insert_self _ _)).2 _ (ha k (mem_insert_self _ _)).2 h⟩)
      rw [card_insert_of_notMem nk] at big
      omega
    have hh := ht.1 i (mem_insert_self _ _)
    rw [bm] at hh
    exact (mem_union.mp hh).elim (new i hi ni) (new j hj nj)
  have good : ∃ t, Transversal ((insert i J).erase i) B E' t := by
    rw [erase_insert ni]
    exact ⟨f,fun k hk => by rw [bk k hk]; exact hf.1 k hk,
      (hf.anti (filter_subset _ E)).2⟩
  obtain ⟨S,subS,si,Y,ys,cy,dom,-⟩ :=
    dominated_aux _ _ _ _ i rfl ds cr (mem_insert_self _ _) bad good
  have js : j ∉ S := fun h => (mem_insert.mp (subS h)).elim ne nj
  have cs := card_pos.mpr ⟨i,si⟩
  have eq : (insert j S).biUnion C = S.biUnion B := by
    ext x
    simp only [mem_biUnion]
    constructor
    · rintro ⟨k,hk,hx⟩
      rcases mem_insert.mp hk with rfl | hk
      · exact ⟨i,si,bm.symm ▸ (show x ∈ M from mem_union_right _ hx)⟩
      by_cases e : k = i
      · subst k; exact ⟨i,si,by rw [bm]; exact mem_union_left _ hx⟩
      · exact ⟨k,hk,by rw [bk k ((mem_insert.mp (subS hk)).resolve_left e)]; exact hx⟩
    · rintro ⟨k,hk,hx⟩
      rcases mem_insert.mp (subS hk) with rfl | h
      · rw [bm] at hx
        exact (mem_union.mp hx).elim (fun t => ⟨_,mem_insert_of_mem hk,t⟩)
          (fun t => ⟨_,mem_insert_self _ _,t⟩)
      · rw [bk k h] at hx
        exact ⟨k,mem_insert_of_mem hk,hx⟩
  refine ⟨insert j S,insert_subset hj (subS.trans (insert_subset hi ji)),by
    rw [card_insert_of_notMem js]; omega,Y,by rw [eq]; exact ys,by
    rw [card_insert_of_notMem js]; omega,?_⟩
  intro k hk u hu
  have mem : u ∈ (insert j S).biUnion C := mem_biUnion.mpr ⟨k,hk,hu⟩
  rw [eq] at mem
  obtain ⟨a,ha,hua⟩ := mem_biUnion.mp mem
  obtain ⟨y,hy,huy⟩ := dom a ha u hua
  exact ⟨y,hy,(mem_filter.mp huy).1⟩
end BK9
