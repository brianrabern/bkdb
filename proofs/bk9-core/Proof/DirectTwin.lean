import DirectRepeat

/-! # XIV §3. At a twin pair with adjacent exterior contacts, one misses
at least two members of the opposite triangle. -/
namespace BK9.V3.Direct.Frame
open Finset Reverse MuleLists MuleLemmas Tips
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A : Finset V} {q y a b : V} (f : Frame G A q y)

structure Twin : Prop where
  two : f.T.card = 2
  same : f.E q = f.E f.w

variable {f}
omit [Fintype V] [DecidableRel G.Adj] in
theorem Twin.rows (t : f.Twin) {x : V} (h : x ∈ f.T) : f.E x = f.E q := by
  have e : ({q,f.w} : Finset V) = f.T := eq_of_subset_of_card_le
    (insert_subset f.tip (singleton_subset_iff.mpr f.other)) (by rw [card_pair f.ne,t.two])
  rw [← e,mem_insert,mem_singleton] at h
  rcases h with rfl | r
  · rfl
  rw [r,t.same]

omit [Fintype V] [DecidableRel G.Adj] in
theorem Twin.hit (t : f.Twin) (i : a ∈ f.E q) : ∀ x ∈ f.T, G.Adj a x :=
  fun x j => (f.ext _ j _ (by rwa [t.rows j])).1.symm

omit [Fintype V] [DecidableRel G.Adj] in
theorem Twin.three (t : f.Twin) : f.B.card = 3 := by
  have h := f.five.card_eq
  rw [card_union_of_disjoint (f.apart.mono_right subset_union_right),t.two] at h
  omega

omit [Fintype V] [DecidableRel G.Adj] in
theorem Twin.left (t : f.Twin) : G.IsNClique 5 (f.T ∪ A) := by
  refine ⟨?_,by rw [card_union_of_disjoint (f.apart.mono_right subset_union_left),t.two,
    f.triangle.card_eq]⟩
  intro x hx z hz ne
  rcases mem_union.mp hx with i | i <;> rcases mem_union.mp hz with j | j
  · exact f.five.isClique (mem_union_left _ i) (mem_union_left _ j) ne
  · exact f.centre.full _ i _ (mem_union_left _ j)
  · exact (f.centre.full _ j _ (mem_union_left _ i)).symm
  exact f.triangle.isClique i j ne

theorem Twin.one_wing (t : f.Twin) (m : Minimum G) (i : a ∈ f.E q) (j : b ∈ f.E q)
    (ab : a ≠ b) (full : ∀ v ∈ f.B, G.Adj b v) :
    degIn G (insert b f.B) a ≤ 1 := by
  have six : G.IsNClique 6 (insert b (f.T ∪ f.B)) := f.five.insert
    (fun _ h => (mem_union.mp h).elim (t.hit j _) (full _))
  have outside (x) (h : x ∈ f.E q) : x ∉ f.T ∧ x ∉ A ∧ x ∉ f.B := by
    have k := (f.ext _ f.tip _ h).2
    simp only [mem_insert,mem_union,not_or] at k
    exact k.2
  obtain ⟨ao,al,ar⟩ := outside _ i
  obtain ⟨bo,bl,_⟩ := outside _ j
  have eq : (f.T ∪ A) ∩ insert b (f.T ∪ f.B) = f.T := by
    ext x
    simp only [mem_inter,mem_union,mem_insert]
    have notboth : x ∈ A → x ∉ f.B := fun h => disjoint_left.mp f.separate h
    grind
  obtain ⟨_,z,_,r,cap⟩ := edge_wings m t.left six (by rw [eq,t.two])
  have az : a = z := by
    have h := r q (by rw [eq]; exact f.tip)
    have u : a ∈ off (f.T ∪ A) (insert b (f.T ∪ f.B)) := by
      simp [off,ao,al,ar,ab]
    exact mem_singleton.mp (h ▸ mem_anchors.mpr ⟨u,(t.hit i _ f.tip).symm⟩ :
      a ∈ ({z} : Finset V))
  rw [az]
  exact (degIn_mono (by
    intro v k
    rcases mem_insert.mp k with rfl|k
    · exact mem_sdiff.mpr ⟨mem_union_right _ (mem_insert_self ..),by rw [eq]; exact bo⟩
    exact mem_sdiff.mpr ⟨mem_union_right _ (mem_insert_of_mem (mem_union_right _ k)),
      by rw [eq]; exact disjoint_right.mp f.apart (mem_union_right _ k)⟩) _).trans cap

theorem Twin.extra (t : f.Twin) (m : Minimum G) (i : a ∈ f.E q) (j : b ∈ f.E q)
    (ab : G.Adj a b) (full : ∀ v ∈ f.B, G.Adj b v) :
    degIn G f.B a ≤ 1 := by
  exact (degIn_mono (subset_insert b f.B) _).trans (t.one_wing m i j ab.ne full)

theorem Twin.light (t : f.Twin) (m : Minimum G) (i : a ∈ f.E q) (j : b ∈ f.E q)
    (ab : G.Adj a b) (miss : ∃ v ∈ f.B, ¬ G.Adj a v) : degIn G f.B a ≤ 1 := by
  obtain ⟨v,hv,av⟩ := miss
  by_contra! many
  let K := f.T ∪ f.B
  let C := K.erase v
  have vk : v ∈ K := mem_union_right _ hv
  have vo : v ∉ f.T := disjoint_right.mp f.apart (mem_union_right _ hv)
  have sub : f.T ⊆ C := subset_erase.mpr ⟨subset_union_left,vo⟩
  have nc : C.card = 4 := by unfold C; rw [card_erase_of_mem vk,f.five.card_eq]
  have all : ∀ x ∈ C, G.Adj a x := by
    intro x h
    obtain ⟨ne,k⟩ := mem_erase.mp h
    rcases mem_union.mp k with l | l
    · exact t.hit i _ l
    have eq : anchors G f.B a = f.B.erase v := by
      apply eq_of_subset_of_card_le (subset_erase.mpr ⟨filter_subset _ _,fun h => av (mem_anchors.mp h).2⟩)
      rw [card_erase_of_mem hv,t.three]
      exact many
    exact (mem_anchors.mp (show x ∈ anchors G f.B a by rw [eq]; exact mem_erase.mpr ⟨ne,l⟩)).2
  have avn : a ≠ v := fun e =>
    disjoint_left.mp f.dis_wing (mem_union_right _ hv) (e ▸ f.ext_base f.tip i)
  have d : Tips.Display G C a v :=
    ⟨fun _ u _ w ne => f.five.isClique (mem_erase.mp u).2 (mem_erase.mp w).2 ne,
     nc.ge,avn,av,all,fun _ h => f.five.isClique vk (mem_erase.mp h).2 (mem_erase.mp h).1.symm⟩
  have bo : b ∉ K := fun h => (mem_sdiff.mp (f.ext_base f.tip j)).2
    (mem_insert_of_mem (mem_union.mpr ((mem_union.mp h).imp id (mem_union_right _))))
  have ai : a ∉ f.T := fun h => (t.hit i _ h).ne rfl
  have complete : ∀ x ∈ C, G.Adj b x := by
    intro x h
    by_contra no
    have bz : b ∈ Tips.exterior C a v := by
      have bc : b ∉ C := fun h => bo (mem_erase.mp h).2
      simp [Tips.exterior,bc,ab.ne.symm,show b ≠ v from fun e => bo (e ▸ vk)]
    have cap := d.partial_contacts m.childMinimal bz (sub f.tip) h (t.hit j _ f.tip).symm
      (fun e => no e.symm)
    have le := le_degIn_of_subset (G := G) (v := b) (D := C ∪ {a,v}) (T := insert a f.T)
      (insert_subset (by simp) (sub.trans subset_union_left)) (by
        intro x l
        rcases mem_insert.mp l with rfl | l
        · exact ab.symm
        exact t.hit j _ l)
    rw [card_insert_of_notMem ai,t.two] at le
    omega
  have bv : G.Adj b v := by
    by_contra no
    have four : G.IsNClique 4 C := ⟨fun _ u _ w => d.clique _ u _ w,nc⟩
    have six := (four.insert all).insert (a := b) (by
      intro x l
      rcases mem_insert.mp l with rfl | l
      · exact ab.symm
      exact complete _ l)
    have cap := BK9.F.three m six (x := v)
      (by simp [C,avn.symm,show v ≠ b from fun e => bo (e.symm ▸ vk)])
      (by simp : a ∈ insert b (insert a C)) (mem_insert_self ..) ab.ne
      (fun e => av e.symm) (fun e => no e.symm)
    have le := le_degIn_of_subset (G := G) (v := v) (D := insert b (insert a C))
      ((subset_insert ..).trans (subset_insert ..)) d.right
    omega
  apply (not_lt.mpr (t.extra m i j ab ?_)) many
  intro x h
  by_cases e : x = v
  · exact e.symm ▸ bv
  exact complete _ (mem_erase.mpr ⟨e,mem_union_right _ h⟩)

theorem Twin.choose (t : f.Twin) (m : Minimum G) (i : a ∈ f.E q) (j : b ∈ f.E q)
    (ab : G.Adj a b) : degIn G f.B a ≤ 1 ∨ degIn G f.B b ≤ 1 := by
  by_cases h : ∃ v ∈ f.B, ¬ G.Adj a v
  · exact .inl (t.light m i j ab h)
  push Not at h
  exact .inr (t.extra m j i ab.symm h)

end BK9.V3.Direct.Frame
