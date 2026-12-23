import DirectExtra

/-! # XIV §4.3. Two prescriptions using different B rows, including a high H wing member. -/
namespace BK9.V3.Direct
open Finset Reverse MuleLists MuleLemmas Tips
variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel J.Adj] {A B S L : Finset V}
    {q y p z a b x : V} {f : Frame G A q y} {g : Frame G B p z}

theorem Link.two_v (l : Link J S L f g) (m : Minimum G) (dis : Disjoint f.block g.block)
    (t : f.Twin) (i : a ∈ f.E q) (k : a ∈ L)
    (h : b ∈ L ∨ Wing f b) (old : b ∈ outer f g)
    (xi : x ∈ L) (ab : a ≠ b) (ax : a ≠ x) (xb : x ≠ b)
    (light : degIn G f.B a ≤ 1) : Prepared f g {x,b} True := by
  have n := le_card_sdiff (anchors G f.B a) f.B
  rw [t.three] at n
  unfold degIn at light
  obtain ⟨v,vi,u,ui,vu⟩ := one_lt_card.mp (show 1 < (f.B \ anchors G f.B a).card by omega)
  obtain ⟨hv,av⟩ := mem_sdiff.mp vi
  obtain ⟨hu,au⟩ := mem_sdiff.mp ui
  obtain ⟨s,hs,sv⟩ := f.cross v hv
  have ao (x) (j : x ∈ A ∪ f.B) : a ≠ x :=
    fun e => disjoint_left.mp f.dis_wing j (e ▸ f.ext_base f.tip i)
  have as' := ao _ (mem_union_left _ hs)
  have va := ao _ (mem_union_right _ hv)
  have us : u ≠ s := fun e => disjoint_left.mp f.separate hs (e ▸ hu)
  have d : Double f false s v a u :=
    ⟨hs,hv,sv,fun e => au (mem_anchors.mpr ⟨hu,e⟩),by simp [as',va,us,vu.symm],
      .inr ⟨rfl,i,mem_union_right _ hu,l.fp.clean _ (l.inside _ k).1 _ hs,
        fun e => av (mem_anchors.mpr ⟨hv,e.symm⟩)⟩⟩
  let D : Finset V := {a,x,b}
  have sub : D ⊆ outer f g :=
    insert_subset (l.out k) (insert_subset (l.out xi) (singleton_subset_iff.mpr old))
  have cost : Cost G (window f g D) false a u := by
    have cu := f.right_cost m hu (window_sub dis D)
    rcases h with h|h
    · have cap := l.cost m dis t i k (X := {x,b}) (D := D)
        (insert_subset (by simp [D]) (singleton_subset_iff.mpr (by simp [D])))
        (insert_subset xi (singleton_subset_iff.mpr h)) (by simp [ax,ab])
      rw [card_pair xb] at cap
      exact ⟨by omega,cu,by change _ + 0 ≤ 9; omega⟩
    have cap := l.cost m dis t i k (X := {x}) (D := D) (by simp [D])
      (singleton_subset_iff.mpr xi) (by simp [ax])
    rw [card_singleton] at cap
    have cv := h.cheap m hu (window_sub dis D) (window_off f g old (by simp [D]))
    exact ⟨by omega,cu,by change _ + 0 ≤ 9; omega⟩
  exact d.prepare m dis sub (subset_insert ..)
    (by intro z h; exact mem_singleton.mpr ((mem_insert.mp (mem_sdiff.mp h).1).resolve_right
      (mem_sdiff.mp h).2))
    (.inr ⟨mem_insert_self ..,by simp [ab,ax]⟩) (basic_cost m hs hv (window_sub dis _))
    cost (fun e => by contradiction) True
    (fun _ => ⟨fun j => disjoint_left.mp f.dis_wing (mem_union_left _ j)
      (f.ext_base f.tip i),hu⟩)

/-- The only partition fact about a high contact of a twin pair used here. -/
def TwinContacts (f : Frame G A q y) (L : Finset V) :=
  f.Twin → ∀ a ∈ f.E q, a ∈ L ∨ Wing f a

theorem Link.choose_extra (l : Link J S L f g) (m : Minimum G)
    (t : f.Twin) (contact : TwinContacts f L) (one : ∃ a ∈ f.E q, a ∈ L) :
    ∃ a ∈ f.E q, ∃ b ∈ f.E q, a ≠ b ∧ a ∈ L ∧ (b ∈ L ∨ Wing f b) ∧
      degIn G f.B a ≤ 1 := by
  obtain ⟨a,i,k⟩ := one
  obtain ⟨b,j⟩ := card_pos.mp (show 0 < ((f.E q).erase a).card by
    rw [card_erase_of_mem i,f.pair _ f.tip]; decide)
  obtain ⟨ba,j⟩ := mem_erase.mp j
  rcases contact t _ j with h|h
  · rcases t.choose m i j (l.sub (l.clique _ k _ h ba.symm)) with le|le
    · exact ⟨a,i,b,j,ba.symm,k,.inl h,le⟩
    exact ⟨b,j,a,i,ba,h,.inl k,le⟩
  exact ⟨a,i,b,j,ba.symm,k,.inr h,
    (degIn_mono (subset_insert b f.B) _).trans (t.one_wing m i j ba.symm h.hit)⟩

end BK9.V3.Direct
