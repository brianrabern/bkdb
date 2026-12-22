import DirectWing

/-! # XIV §4. Basic repeat plus a low paired with a second triangle row. -/
namespace BK9.V3.Direct
open Finset Reverse MuleLists MuleLemmas Tips
variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel J.Adj] {A B S L R D : Finset V}
    {q y p z a b s v u : V} {f : Frame G A q y} {g : Frame G B p z}

omit [DecidableRel G.Adj] in
theorem Link.neighbour (l : Link J S L f g) (i : a ∈ L) :
    ∃ t, (t = p ∨ t = z) ∧ G.Adj a t := by
  rcases (l.meet _ i).2 with e|e
  · exact ⟨p,.inl rfl,l.sub e.symm⟩
  exact ⟨z,.inr rfl,l.sub e.symm⟩

theorem Link.cost (l : Link J S L f g) (m : Minimum G)
    (dis : Disjoint f.block g.block) (t : f.Twin) (i : a ∈ f.E q) (k : a ∈ L)
    {X : Finset V} (sub : X ⊆ D) (xl : X ⊆ L) (out : a ∉ X) :
    degIn G (window f g D) a + X.card ≤ 6 := by
  obtain ⟨r,h,e⟩ := l.neighbour k
  have rg : r ∈ g.block := h.elim (fun u => u.symm ▸ g.middle g.tip) (fun u => u.symm ▸ g.tip_y)
  have rt : r ∉ f.T := fun j => disjoint_right.mp dis rg (f.middle j)
  have rx : r ∉ X := fun j => (mem_sdiff.mp (mem_inter.mp (l.out (xl j))).2).2 rg
  have rw : r ∉ window f g D := by
    intro j
    rcases mem_union.mp j with j|j
    · exact (mem_sdiff.mp (mem_inter.mp (mem_sdiff.mp j).1).2).2 rg
    rcases h with rfl|rfl
    · exact disjoint_left.mp g.apart g.tip j
    exact g.yout (mem_union_right _ j)
  have xt : Disjoint X f.T := disjoint_left.mpr (fun _ j =>
    disjoint_right.mp f.dis_base (mem_inter.mp (l.out (xl j))).1)
  have bound := deleted_neighbors m (G := G) (z := a) (S := window f g D)
    (A := insert r (X ∪ f.T)) (by
      intro v j
      refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
      intro o
      rcases mem_insert.mp o with rfl|o
      · exact rw j
      rcases mem_union.mp o with o|o
      · exact window_off f g (l.out (xl o)) (sub o) j
      exact disjoint_left.mp f.dis_base o (window_sub dis D j))
    (by
      intro v j
      rcases mem_insert.mp j with rfl|j
      · exact e
      rcases mem_union.mp j with j|j
      · exact l.sub (l.clique a k v (xl j) (fun h => out (h.symm ▸ j)))
      exact t.hit i _ j)
  rw [card_insert_of_notMem (by simp [rx,rt]),card_union_of_disjoint xt,t.two] at bound
  omega

theorem basic_cost (m : Minimum G) (hs : s ∈ A) (hv : v ∈ f.B)
    (sub : R ⊆ f.base) : Cost G R false s v := by
  have h := f.left_cost m hs sub
  have k := f.right_cost m hv sub
  exact ⟨by omega,k,by change _ + 0 ≤ 9; omega⟩

theorem Link.extra (l : Link J S L f g) (m : Minimum G) (dis : Disjoint f.block g.block)
    (t : f.Twin) (i : a ∈ f.E q) (k : a ∈ L) (h : b ∈ L)
    (ab : a ≠ b) (miss : ∃ v ∈ f.B, ¬ G.Adj a v) : Prepared f g {b} := by
  obtain ⟨v,hv,av⟩ := miss
  obtain ⟨s,hs,sv⟩ := f.cross v hv
  obtain ⟨u,hu,us,_⟩ := spare f.triangle.card_eq s s
  have sa := l.fp.clean a (l.inside _ k).1
  have ao (x) (w : x ∈ A ∪ f.B) : a ≠ x :=
    fun e => disjoint_left.mp f.dis_wing w (e ▸ f.ext_base f.tip i)
  have as' := ao _ (mem_union_left _ hs)
  have va := ao _ (mem_union_right _ hv)
  have uv : u ≠ v := fun e => disjoint_left.mp f.separate hu (e.symm ▸ hv)
  have d : Double f false s v a u :=
    ⟨hs,hv,sv,fun e => sa _ hu e.symm,by simp [as',va,us,uv],
      .inr ⟨rfl,i,mem_union_left _ hu,sa _ hs,fun e => av e.symm⟩⟩
  have del : ({a,b} : Finset V) ⊆ outer f g := insert_subset (l.out k) (singleton_subset_iff.mpr (l.out h))
  have cap := l.cost m dis t i k (X := {b}) (D := {a,b}) (by simp)
    (singleton_subset_iff.mpr h) (by simp [ab])
  rw [card_singleton] at cap
  have cu := f.left_cost m hu (window_sub dis {a,b})
  exact d.prepare m dis del (by simp) (by intro x h; simp only [mem_sdiff,mem_insert,mem_singleton] at h ⊢; tauto) (.inr (by simp [ab]))
    (basic_cost m hs hv (window_sub dis _))
    ⟨by omega,by omega,by change _ + 0 ≤ 9; omega⟩ (fun e => by contradiction)
    False (fun i => i.elim)

end BK9.V3.Direct
