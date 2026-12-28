import TriDouble

/-! Sliding through a triangle. All moves here are ordinary slides
along edges, with no simultaneous change of several colors. -/
namespace Reopen.Door.Clear.Tri
open SimpleGraph Finset Function
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q R U : Finset V} {x y z u v : V}

def Hole (G : SimpleGraph V) (f : V → C) (x : V) :=
  ∀ a, a ≠ x → ∀ b, b ≠ x → G.Adj a b → f a ≠ f b

def Once (G : SimpleGraph V) (f : V → C) (x y : V) :=
  G.Adj x y ∧ ∀ w, G.Adj x w → f w = f y → w = y

variable {f : V → C}

omit [Fintype V] [DecidableRel G.Adj] in
theorem Once.slide (h : Hole G f x) (m : Once G f x y) :
    Hole G (update f x (f y)) y := by
  intro a ay b by' e
  by_cases xa : a = x
  · subst a
    rw [update_self,update_of_ne e.ne.symm]
    exact fun l => by' (m.2 b e l.symm)
  by_cases xb : b = x
  · subst b
    rw [update_self,update_of_ne e.ne]
    exact fun l => ay (m.2 a e.symm l)
  rw [update_of_ne xa,update_of_ne xb]
  exact h _ xa _ xb e

omit [Fintype V] [DecidableRel G.Adj] in
theorem allSeen (bad : ¬G.Colorable 4) (h : Hole G f x) (i : C) :
    ∃ y, G.Adj x y ∧ f y = i := by
  by_contra! miss
  apply bad
  refine ⟨Coloring.mk (update f x i) ?_⟩
  intro a b e
  by_cases l : a = x
  · subst a
    rw [update_self,update_of_ne e.ne.symm]
    exact (miss _ e).symm
  by_cases r : b = x
  · subst b
    rw [update_self,update_of_ne e.ne]
    exact miss _ e.symm
  rw [update_of_ne l,update_of_ne r]
  exact h _ l _ r e

theorem seen (bad : ¬G.Colorable 4) (h : Hole G f x) :
    #((G.neighborFinset x).image f) = 4 := by
  classical
  have all : (G.neighborFinset x).image f = univ := by
    apply eq_univ_of_forall
    intro i
    obtain ⟨y,m,e⟩ := allSeen bad h i
    exact mem_image.mpr ⟨y,(mem_neighborFinset ..).mpr m,e⟩
  rw [all,card_univ,Fintype.card_fin]

theorem lowSlide (bad : ¬G.Colorable 4) (h : Hole G f x) (lo : G.degree x ≤ 4)
    (e : G.Adj x y) : Once G f x y := by
  have le := seen bad h
  have inj : Set.InjOn f ↑(G.neighborFinset x) :=
    card_image_iff.mp (le_antisymm card_image_le (by rw [card_neighborFinset_eq_degree,le]; exact lo))
  exact ⟨e,fun _ a d => inj ((mem_neighborFinset ..).mpr a) ((mem_neighborFinset ..).mpr e) d⟩

/-- At a high blank there are exactly two positions in the repeated
color. If only three specified neighbors can donate, they must all
donate, and the other two neighbors agree. -/
theorem jam (bad : ¬G.Colorable 4) (h : Hole G f x) (hi : G.degree x = 5)
    (A : Finset V) (sz : #A ≤ 3) (stop : ∀ y, Once G f x y → y ∈ A) :
    A ⊆ G.neighborFinset x ∧ #A = 3 ∧
    (∀ y ∈ A, Once G f x y) ∧
    ∀ y ∉ A, G.Adj x y → ∀ z ∉ A, G.Adj x z → f y = f z := by
  let N := G.neighborFinset x
  have size : #N = 5 := (card_neighborFinset_eq_degree ..).trans hi
  have four : #(N.image f) = 4 := seen bad h
  obtain ⟨a,ma,b,mb,d,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (show #(N.image f) < #N by omega) (f := f) (fun _ m => mem_image_of_mem _ m)
  have inj (a b) (ma : a ∈ N) (mb : b ∈ N) (d : a ≠ b) (e : f a = f b) :
      Set.InjOn f ↑(N.erase a) := by
    have same : N.image f ⊆ (N.erase a).image f := by
      intro i m
      obtain ⟨v,hv,rfl⟩ := mem_image.mp m
      by_cases m : v = a
      · exact mem_image.mpr ⟨b,mem_erase.mpr ⟨d.symm,mb⟩,e.symm.trans (congrArg f m.symm)⟩
      exact mem_image.mpr ⟨_,mem_erase.mpr ⟨m,hv⟩,rfl⟩
    exact card_image_iff.mp (le_antisymm card_image_le (by
      rw [card_erase_of_mem ma,size]; have := card_le_card same; omega))
  let D := N \ {a,b}
  have sub : ({a,b} : Finset V) ⊆ N := insert_subset ma (singleton_subset_iff.mpr mb)
  have three : #D = 3 := by unfold D; rw [card_sdiff_of_subset sub,card_pair d,size]
  have free (v) (mv : v ∈ D) : Once G f x v := by
    obtain ⟨n,k⟩ := mem_sdiff.mp mv
    simp only [mem_insert,mem_singleton,not_or] at k
    refine ⟨(mem_neighborFinset ..).mp n,fun w j m => ?_⟩
    by_cases e : w = a
    · subst w
      exact inj b a mb ma d.symm eq.symm (mem_erase.mpr ⟨d,ma⟩)
        (mem_erase.mpr ⟨k.2,n⟩) m
    exact inj a b ma mb d eq (mem_erase.mpr ⟨e,(mem_neighborFinset ..).mpr j⟩)
      (mem_erase.mpr ⟨k.1,n⟩) m
  have same := eq_of_subset_of_card_le (show D ⊆ A from fun v m => stop _ (free v m))
    (sz.trans three.ge)
  subst A
  have two (v) (m : v ∉ D) (e : G.Adj x v) : f v = f b := by
    have inP : v ∈ ({a,b} : Finset V) :=
      Classical.byContradiction fun n => m (mem_sdiff.mpr ⟨(mem_neighborFinset ..).mpr e,n⟩)
    simp at inP; rcases inP with rfl|rfl <;> first | exact eq | rfl
  exact ⟨sdiff_subset,three,free,fun v m j w k e => (two v m j).trans (two w k e).symm⟩


/-- Every departure here uses the requested first edge xi. -/
def Passage (G : SimpleGraph V) (Q : Finset V) (f : V → C) (x i : V) :=
  Once G f x i ∧
    let g := update f x (f i)
    (∃ y ∉ Q, y ≠ x ∧ Once G g i y) ∨
    ∃ j ∈ Q, Once G g i j ∧ ∃ y ∉ Q, y ≠ x ∧ Once G (update g i (g j)) j y

def Wall (G : SimpleGraph V) (Q : Finset V) (f : V → C) (x : V) :=
  Common G Q x ∧ ∃ d, (∀ q ∈ Q, f q ≠ d) ∧
    ∀ q ∈ Q, ∀ y ∉ Q, y ≠ x → G.Adj q y → f y = d

theorem missingAt (bad : ¬G.Colorable 4) (T : Triple G Q) (m : u ∈ Q)
    (h : Hole G f u) (out : x ∉ Q) {d : C}
    (miss : ∀ v ∈ insert x (Q.erase u), f v ≠ d)
    (stop : ∀ y, Once G f u y → y ∈ Q ∨ y = x) :
    G.Adj u x ∧ (∀ j ∈ Q, j ≠ u → Once G f u j) ∧
    ∀ y ∉ Q, y ≠ x → G.Adj u y → f y = d := by
  let A := insert x (Q.erase u)
  have small : #A ≤ 3 := by
    unfold A; rw [card_insert_of_notMem (by simp [out]),card_erase_of_mem m,T.size]
  have rule (y) (p : Once G f u y) : y ∈ A := by
    rcases stop _ p with k|k
    · exact mem_insert_of_mem (mem_erase.mpr ⟨p.1.ne.symm,k⟩)
    exact mem_insert.mpr (.inl k)
  obtain ⟨sub,_,all,pair⟩ := jam bad h (T.high _ m) A small rule
  obtain ⟨z,j,val⟩ := allSeen bad h d
  have nz : z ∉ A := fun mz => miss z mz val
  refine ⟨(mem_neighborFinset ..).mp (sub (mem_insert_self ..)),fun i l ne =>
    all _ (mem_insert_of_mem (mem_erase.mpr ⟨ne,l⟩)),?_⟩
  exact fun _ n k e => (pair _ (by simp [A,n,k]) e _ nz j).trans val

theorem passageOrWall (bad : ¬G.Colorable 4) (T : Triple G Q) (c : Cap G)
    (h : Hole G f x) (out : x ∉ Q) (m : u ∈ Q) (e : G.Adj x u) :
    Passage G Q f x u ∨ Wall G Q f x := by
  have step := lowSlide bad h (T.low c ⟨out,u,m,e.symm⟩) e
  let g := update f x (f u)
  obtain ⟨d,_,n⟩ := exists_mem_notMem_of_card_lt_card
    (show #(Q.image f) < #(univ : Finset C) by
      rw [card_univ,Fintype.card_fin]; exact card_image_le.trans_lt (by rw [T.size]; decide))
  have free (a) (ma : a ∈ Q) : f a ≠ d := fun he => n (mem_image.mpr ⟨a,ma,he⟩)
  have miss (a) (ma : a ∈ insert x Q) : g a ≠ d := by
    rcases mem_insert.mp ma with rfl|k
    · simp [g,free _ m]
    rw [show g a = f a from update_of_ne (show a ≠ x by rintro rfl; contradiction) ..]
    exact free _ k
  by_cases exit : Passage G Q f x u
  · exact .inl exit
  have stop (y) (p : Once G g u y) : y ∈ Q ∨ y = x := by
    by_contra! no
    exact exit ⟨step,.inl ⟨y,no.1,no.2,p⟩⟩
  obtain ⟨_,pivot,first⟩ := missingAt bad T m (step.slide h) out (d := d)
    (fun a ma => miss a (insert_subset_insert x (erase_subset ..) ma)) stop
  have other (j) (l : j ∈ Q) (ne : j ≠ u) :
      G.Adj j x ∧ ∀ y ∉ Q, y ≠ x → G.Adj j y → f y = d := by
    have p := pivot j l ne
    have block (y) (s : Once G (update g u (g j)) j y) : y ∈ Q ∨ y = x := by
      by_contra! no
      exact exit ⟨step,.inr ⟨j,l,p,y,no.1,no.2,s⟩⟩
    have absent (a) (ma : a ∈ insert x (Q.erase j)) : update g u (g j) a ≠ d := by
      by_cases eq : a = u
      · subst a; rw [update_self]; exact miss j (mem_insert_of_mem l)
      rw [update_of_ne eq]
      exact miss a (insert_subset_insert x (erase_subset ..) ma)
    obtain ⟨r,_,last⟩ := missingAt bad T l (p.slide (step.slide h)) out absent block
    refine ⟨r,fun y ny yx a => ?_⟩
    have yu : y ≠ u := by rintro rfl; contradiction
    simpa [g,update_of_ne yu,update_of_ne yx] using last y ny yx a
  right
  refine ⟨⟨out,fun j l => ?_⟩,d,free,fun j l y ny yx a => ?_⟩
  · by_cases eq : j = u
    · exact eq.symm ▸ e.symm
    exact (other _ l eq).1
  by_cases eq : j = u
  · subst j
    simpa [g,update_of_ne yx] using first y ny yx a
  exact (other _ l eq).2 _ ny yx a

/-- Even an arbitrary rearrangement confined to the four vertices
cannot create an external donor at a triangle port. -/
theorem Wall.stops (T : Triple G Q) (w : Wall G Q f x) {g : V → C}
    (same : ∀ a ∉ Q, a ≠ x → g a = f a) (m : u ∈ Q)
    (ny : y ∉ Q) (d : y ≠ x) (s : Once G g u y) : False := by
  obtain ⟨_,b,_,all⟩ := w
  have sub : G.neighborFinset u \ Q ⊆ ({x,y} : Finset V) := by
    intro z mz
    obtain ⟨e,n⟩ := mem_sdiff.mp mz
    rw [mem_neighborFinset] at e
    by_cases a : z = x
    · exact mem_insert.mpr (.inl a)
    have eq : g z = g y := by rw [same _ n a,same _ ny d,all _ m z n a e,all _ m y ny d s.1]
    exact mem_insert_of_mem (mem_singleton.mpr (s.2 z e eq))
  have h := card_le_card sub
  rw [T.outside m,card_pair d.symm] at h
  omega

theorem passage_iff (bad : ¬G.Colorable 4) (T : Triple G Q) (c : Cap G)
    (h : Hole G f x) (out : x ∉ Q) (m : u ∈ Q) (e : G.Adj x u) :
    Passage G Q f x u ↔ ¬Wall G Q f x := by
  refine ⟨fun p w => ?_, (passageOrWall bad T c h out m e).resolve_right⟩
  rcases p.2 with ⟨y,n,d,s⟩|⟨j,mj,_,y,n,d,s⟩
  · exact w.stops T (fun _ _ a => update_of_ne a ..) m n d s
  refine w.stops T ?_ mj n d s
  intro a na ne
  rw [update_of_ne (show a ≠ u by rintro rfl; contradiction),update_of_ne ne]

def ExitTo (G : SimpleGraph V) (Q : Finset V) (f : V → C) (x i y : V) :=
  Once G f x i ∧ y ∉ Q ∧ y ≠ x ∧
    let g := update f x (f i)
    Once G g i y ∨ ∃ j ∈ Q, Once G g i j ∧ Once G (update g i (g j)) j y

omit [Fintype V] [DecidableRel G.Adj] in
theorem ExitTo.run (p : ExitTo G Q f x u y) (h : Hole G f x)
    (out : x ∉ Q) (m : u ∈ Q) :
    Touch G Q y ∧ ∃ g, Hole G g y ∧ g x = f u ∧ ∀ z ∉ Q, z ≠ x → g z = f z := by
  have xu := p.1.1.ne
  have a := p.1.slide h
  obtain ⟨_,n,_,s|⟨j,mj,r,s⟩⟩ := p
  · refine ⟨⟨n,u,m,s.1⟩,_,s.slide a,?_,?_⟩
    · rw [update_of_ne xu,update_self]
    intro z nz ne
    rw [update_of_ne (show z ≠ u by rintro rfl; contradiction),update_of_ne ne]
  refine ⟨⟨n,j,mj,s.1⟩,_,s.slide (r.slide a),?_,?_⟩
  · rw [update_of_ne (show x ≠ j by rintro rfl; contradiction),update_of_ne xu,update_self]
  intro z nz ne
  rw [update_of_ne (show z ≠ j by rintro rfl; contradiction),
    update_of_ne (show z ≠ u by rintro rfl; contradiction),update_of_ne ne]

omit [Fintype V] [DecidableRel G.Adj] in
theorem Passage.exists_exit (p : Passage G Q f x u) : ∃ y, ExitTo G Q f x u y := by
  rcases p.2 with ⟨y,n,d,s⟩|⟨j,mj,r,y,n,d,s⟩
  · exact ⟨y,p.1,n,d,.inl s⟩
  exact ⟨y,p.1,n,d,.inr ⟨j,mj,r,s⟩⟩

end Reopen.Door.Clear.Tri
