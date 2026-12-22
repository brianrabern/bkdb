import TwinMerge

/-! # Replacing a low vertex by a clone of its low neighbour -/

namespace BK9.V3
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G H : SimpleGraph V} {S W : Finset V}
variable {x y a b : V}

/-- Keep every edge avoiding y and make y a twin of x. -/
def cloneAt (G : SimpleGraph V) (x y : V) : SimpleGraph V where
  Adj u v := (u ≠ y ∧ v ≠ y ∧ G.Adj u v) ∨
    (u = y ∧ v ≠ y ∧ (v = x ∨ G.Adj x v)) ∨
    (v = y ∧ u ≠ y ∧ (u = x ∨ G.Adj x u))
  symm := by
    constructor
    rintro u v (⟨hu,hv,e⟩ | h | h)
    · exact .inl ⟨hv,hu,e.symm⟩
    · exact .inr (.inr h)
    · exact .inr (.inl h)
  loopless := by
    constructor
    intro u h
    rcases h with h | h | h
    · exact h.2.2.ne rfl
    · exact h.2.1 h.1
    · exact h.2.1 h.1

omit [DecidableEq V] in
theorem cloneAt_outside (ha : a ≠ y) (hb : b ≠ y) :
    (cloneAt G x y).Adj a b ↔ G.Adj a b := by simp [cloneAt,ha,hb]

omit [DecidableEq V] in
theorem cloneAt_link (ha : a ≠ y) :
    (cloneAt G x y).Adj y a ↔ a = x ∨ G.Adj x a := by simp [cloneAt,ha]

/-- For a critical pair of lows, the exterior colours on the three neighbours
of x other than y must be distinct. The clone would leave only two colours. -/
theorem CriticalOn.clone_bad [DecidableRel G.Adj] (h : CriticalOn G S)
    (hx : x ∈ S) (hy : y ∈ S) (lx : degIn G S x = 4) (ly : degIn G S y = 4)
    (xy : G.Adj x y) : ¬ ColOn (cloneAt G x y) S 4 := by
  rintro ⟨c,bc,oc⟩
  let D : Finset V := {x,y}
  have ds : D ⊆ S := insert_subset hx (singleton_subset_iff.mpr hy)
  have xd : x ∈ D := by simp [D]
  have yd : y ∈ D := by simp [D]
  have out {v} (hv : v ∈ S \ D) : v ≠ y := by rintro rfl; exact (mem_sdiff.mp hv).2 yd
  have col : FourOn G (S \ D) c := ⟨fun _ hv => bc _ (mem_sdiff.mp hv).1,by
    intro a ha b hb e
    exact oc a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1
      ((cloneAt_outside (out ha) (out hb)).mpr e)⟩
  have low : D ⊆ lowPart G 4 S :=
    insert_subset (mem_filter.mpr ⟨hx,lx⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hy,ly⟩))
  have cl : CliqueOn G D := by
    intro u hu v hv ne
    have := xy.symm
    simp only [D,mem_insert,mem_singleton] at hu hv
    grind
  let C := (anchors G (S \ D) x).image c
  have three : C.card = 3 := by
    unfold C
    rw [card_image_of_injOn (h.no_repetition low (clique_two_conn cl).1 col xd)]
    change degIn G (S \ D) x = 3
    have add := degIn_union (G := G) (disjoint_sdiff (s := D) (t := S)) x
    rw [union_sdiff_of_subset ds,lx] at add
    have d := cl.degIn_add_one xd
    have size : D.card = 2 := card_pair xy.ne
    omega
  have sub : C ⊆ range 4 := image_subset_iff.mpr
    (fun v hv => mem_range.mpr (col.bound _ (mem_anchors.mp hv).1))
  have cx : c x ∉ C := by
    intro k
    obtain ⟨v,hv,eq⟩ := mem_image.mp k
    obtain ⟨hv,e⟩ := mem_anchors.mp hv
    exact oc x hx v (mem_sdiff.mp hv).1 ((cloneAt_outside xy.ne (out hv)).mpr e) eq.symm
  have cy : c y ∉ C := by
    intro k
    obtain ⟨v,hv,eq⟩ := mem_image.mp k
    obtain ⟨hv,e⟩ := mem_anchors.mp hv
    exact oc y hy v (mem_sdiff.mp hv).1 ((cloneAt_link (out hv)).mpr (.inr e)) eq.symm
  have ne : c y ≠ c x := oc y hy x hx ((cloneAt_link xy.ne).mpr (.inl rfl))
  have le := card_le_card (insert_subset (mem_range.mpr (bc y hy))
    (insert_subset (mem_range.mpr (bc x hx)) sub))
  rw [card_insert_of_notMem (by simp [ne,cy]),card_insert_of_notMem cx,three,card_range] at le
  omega

theorem CriticalOn.clone_twins [DecidableRel G.Adj] [DecidableRel H.Adj]
    (cr : CriticalOn H W) (sub : W ⊆ S) (le : H ≤ cloneAt G x y)
    (hy : y ∈ S) (lx : degIn G S x = 4) (xy : G.Adj x y)
    (yw : y ∈ W) : LowTwins H W x y := by
  have eqy : anchors H W y = insert x ((anchors G S x).erase y) := by
    have ys : y ∈ anchors G S x := mem_anchors.mpr ⟨hy,xy⟩
    have sz : (insert x ((anchors G S x).erase y)).card = 4 := by
      rw [card_insert_of_notMem (fun k => (mem_anchors.mp (mem_erase.mp k).2).2.ne rfl),
        card_erase_of_mem ys]
      change degIn G S x - 1 + 1 = 4
      omega
    apply eq_of_subset_of_card_le _ (sz.le.trans (cr.min_degree yw))
    intro v hv
    obtain ⟨vw,e⟩ := mem_anchors.mp hv
    rcases (cloneAt_link e.ne.symm).mp (le e) with vx | xv
    · exact mem_insert.mpr (.inl vx)
    · exact mem_insert_of_mem (mem_erase.mpr ⟨e.ne.symm,mem_anchors.mpr ⟨sub vw,xv⟩⟩)
  have xw := mem_anchors.mp (show x ∈ anchors H W y by simp [eqy])
  have eqx : anchors H W x = anchors G S x := by
    apply eq_of_subset_of_card_le _ (lx.le.trans (cr.min_degree xw.1))
    intro v hv
    obtain ⟨vw,e⟩ := mem_anchors.mp hv
    refine mem_anchors.mpr ⟨sub vw,?_⟩
    by_cases vy : v = y
    · exact vy.symm ▸ xy
    · exact (cloneAt_outside xy.ne vy).mp (le e)
  have ly : degIn H W y = 4 := by
    rw [degIn,eqy,card_insert_of_notMem (fun k =>
      (mem_anchors.mp (mem_erase.mp k).2).2.ne rfl),
      card_erase_of_mem (mem_anchors.mpr ⟨hy,xy⟩)]
    change degIn G S x - 1 + 1 = 4
    omega
  refine ⟨xw.1,yw,xw.2.symm,by rw [degIn,eqx];exact lx,ly,?_⟩
  ext v
  by_cases hv : v ∈ W \ {x,y}
  · obtain ⟨vw,no⟩ := mem_sdiff.mp hv
    have vx : v ≠ x := fun e => no (mem_insert.mpr (.inl e))
    have vy : v ≠ y := fun e => no (mem_insert_of_mem (mem_singleton.mpr e))
    have h : v ∈ anchors H W y ↔ v ∈ anchors H W x := by
      rw [eqy,eqx]
      simp [vx,vy]
    simp only [mem_anchors,hv,vw,true_and] at h ⊢
    exact h.symm
  · simp [mem_anchors,hv]

end BK9.V3
