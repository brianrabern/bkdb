import DirectCombo

/-! # XIV §4. Coloured rows after one double and one basic test. -/
namespace BK9.V3.Direct
open Finset Reverse MuleLists MuleLemmas Tips
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A B R D : Finset V} {q y p z a b s v u : V} {f : Frame G A q y} {g : Frame G B p z}
    {j : Bool}

structure Stage (f : Frame G A q y) (g : Frame G B p z) (D R : Finset V)
    (c : V → ℕ) (free : Prop := False) : Prop where
  good : Good G c R
  old : outer f g \ D ⊆ R
  blank : Disjoint D R
  dis : Disjoint f.T R
  arm : Armed f R c
  spare : ∃ x ∈ A, x ∉ R
  bonus : free → ∃ x ∈ A, x ∉ R ∧ ∃ t ∈ A, t ∉ R ∧ x ≠ t
  yout : y ∉ R
  other : ∃ b : g.Basic, Initial g b R c

def Prepared (f : Frame G A q y) (g : Frame G B p z) (D : Finset V) (free : Prop := False) :=
  ∃ R c, Stage f g D R c free

abbrev window (f : Frame G A q y) (g : Frame G B p z) (D : Finset V) :=
  (outer f g \ D) ∪ (B ∪ g.B)

omit [DecidableRel G.Adj] in
theorem window_sub (dis : Disjoint f.block g.block) (D : Finset V) :
    window f g D ⊆ f.base := union_subset (sdiff_subset.trans inter_subset_left)
  (fun _ k => mem_sdiff.mpr ⟨mem_univ _,disjoint_right.mp dis (g.wings_sub k)⟩)

omit [DecidableRel G.Adj] in
theorem window_off (f : Frame G A q y) (g : Frame G B p z)
    (i : a ∈ outer f g) (k : a ∈ D) : a ∉ window f g D := by
  intro h
  exact disjoint_right.mp g.dis_wing (mem_inter.mp i).2
    ((mem_union.mp h).resolve_left (fun l => (mem_sdiff.mp l).2 k))

theorem Double.prepare (k : Double f j s v a u) (m : Minimum G) (dis : Disjoint f.block g.block)
    {E : Finset V} (del : D ⊆ outer f g) (cut : E ⊆ D)
    (diff : D \ E ⊆ {a}) (extra : (a ∈ A ∧ D = E) ∨ (a ∈ D ∧ a ∉ E))
    (c : Cost G (window f g D) j s v) (d : Cost G (window f g D) j a u)
    (safe : Secure G (outer f g \ D) (pairs s v a u) j) :
    ∀ free : Prop, (free → a ∉ A ∧ u ∈ f.B) → Prepared f g E free := by
  intro free fast
  have sw : s ∈ A ∪ f.B := mem_union_left _ k.hs
  have vw : v ∈ A ∪ f.B := mem_union_right _ k.hv
  have uw : u ∈ A ∪ f.B := k.fork.elim (fun p => mem_union_right _ p.2.2) (fun p => p.2.2.1)
  have sub : ({s,v,a,u} : Finset V) ⊆ (A ∪ f.B) ∪ (D \ E) := by
    refine insert_subset (mem_union_left _ sw) (insert_subset (mem_union_left _ vw)
      (insert_subset ?_ (singleton_subset_iff.mpr (mem_union_left _ uw))))
    exact extra.elim (fun h => mem_union_left _ (mem_union_left _ h.1))
      (fun h => mem_union_right _ (mem_sdiff.mpr h))
  have out : Disjoint D (A ∪ f.B) :=
    f.dis_wing.symm.mono_left (del.trans inter_subset_left)
  have old : Disjoint (outer f g \ D) {s,v,a,u} :=
    (disjoint_union_right.mpr ⟨f.dis_wing.symm.mono_left
      (sdiff_subset.trans inter_subset_left),sdiff_disjoint.mono_right sdiff_subset⟩).mono_right sub
  have other : Disjoint g.block {s,v,a,u} :=
    (disjoint_union_right.mpr ⟨dis.symm.mono_right f.wings_sub,
      disjoint_sdiff.mono_right (sdiff_subset.trans (del.trans inter_subset_right))⟩).mono_right sub
  obtain ⟨H,h,le,hi,ai,gc,arm,b⟩ := k.run m (R := outer f g \ D) sdiff_subset old other c d safe
  have size : H ⊆ window f g D ∪ ((A ∪ f.B) ∪ (D \ E)) :=
    hi.trans (union_subset_union (Subset.refl _) sub)
  have dj : Disjoint f.T H := (disjoint_union_right.mpr
    ⟨f.dis_base.mono_right (window_sub dis _),disjoint_union_right.mpr
      ⟨f.apart,f.dis_base.mono_right (sdiff_subset.trans (del.trans inter_subset_left))⟩⟩).mono_right size
  refine ⟨H,h,gc,?_,?_,dj,arm,?_,?_,?_,b⟩
  · intro x i
    obtain ⟨o,j⟩ := mem_sdiff.mp i
    by_cases q : x ∈ D
    · exact mem_singleton.mp (diff (mem_sdiff.mpr ⟨q,j⟩)) ▸ ai
    exact le (mem_sdiff.mpr ⟨o,q⟩)
  · apply Disjoint.mono_right size
    exact disjoint_union_right.mpr ⟨disjoint_left.mpr (fun _ i =>
      window_off f g (del (cut i)) (cut i)),disjoint_union_right.mpr
      ⟨out.mono_left cut,disjoint_sdiff⟩⟩
  case refine_5 =>
    intro i
    have o := (mem_union.mp (size i)).resolve_left (fun h => f.off_y (window_sub dis D h))
    exact (mem_union.mp o).elim (fun h => f.yout (mem_union_right _ h))
      (fun h => f.off_y (mem_inter.mp (del (mem_sdiff.mp h).1)).1)
  case refine_4 =>
    intro flag
    obtain ⟨ao,ur⟩ := fast flag
    obtain ⟨v₁,i₁,v₂,i₂,n⟩ := one_lt_card.mp
      (show 1 < (A.erase s).card by rw [card_erase_of_mem k.hs,f.triangle.card_eq]; decide)
    have off (x) (i : x ∈ A) (xs : x ≠ s) : x ∉ H := by
      intro h
      have w := (mem_union.mp (hi h)).resolve_left
        (fun l => disjoint_left.mp f.dis_wing (mem_union_left _ i) (window_sub dis D l))
      simp only [mem_insert,mem_singleton] at w
      exact w.elim xs (fun z => z.elim (fun e => disjoint_left.mp f.separate i (e.symm ▸ k.hv))
        (fun z => z.elim (fun e => ao (e ▸ i)) (fun e => disjoint_left.mp f.separate i (e.symm ▸ ur))))
    obtain ⟨m₁,h₁⟩ := mem_erase.mp i₁
    obtain ⟨m₂,h₂⟩ := mem_erase.mp i₂
    exact ⟨v₁,h₁,off _ h₁ m₁,v₂,h₂,off _ h₂ m₂,n⟩
  obtain ⟨x,i,xs,xr⟩ := spare f.triangle.card_eq s (if j then a else u)
  refine ⟨x,i,?_⟩
  intro hx
  have w := (mem_union.mp (hi hx)).resolve_left
    (fun l => disjoint_left.mp f.dis_wing (mem_union_left _ i) (window_sub dis D l))
  simp only [mem_insert,mem_singleton] at w
  rcases k.fork with ⟨on,_,r⟩|⟨on,r,_,_⟩
  · rw [on] at xr
    exact w.elim xs (fun z => z.elim (fun e => disjoint_left.mp f.separate i (e.symm ▸ k.hv))
      (fun z => z.elim xr (fun e => disjoint_left.mp f.separate i (e.symm ▸ r))))
  · rw [on] at xr
    exact w.elim xs (fun z => z.elim (fun e => disjoint_left.mp f.separate i (e.symm ▸ k.hv))
      (fun z => z.elim (fun e => disjoint_left.mp f.dis_wing (mem_union_left _ i)
        (e.symm ▸ f.ext_base f.tip r)) xr))

end BK9.V3.Direct
