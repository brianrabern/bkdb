import DirectDisagree

/-! # XIV §§4.1–3. Two separate displays with a disagreement on the last one. -/
namespace BK9.V3.Direct
open Finset Reverse MuleLists MuleLemmas Tips
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A B R : Finset V} {q y p z d e : V} {f : Frame G A q y} {g : Frame G B p z}

omit [DecidableRel G.Adj] in
theorem complete_set (f : Frame G A q y) (g : Frame G B p z) (sub : outer f g ⊆ R) :
    R ∪ g.block ∪ f.block = univ := by
  refine eq_univ_of_forall fun x => ?_
  by_cases i : x ∈ f.block
  · exact mem_union_right _ i
  by_cases j : x ∈ g.block
  · exact mem_union_left _ (mem_union_right _ j)
  exact mem_union_left _ (mem_union_left _ (sub (mem_inter.mpr
    ⟨mem_sdiff.mpr ⟨mem_univ _,i⟩,mem_sdiff.mpr ⟨mem_univ _,j⟩⟩)))

theorem by_stars (m : Minimum G) (dis : Disjoint f.block g.block)
    (rd : ∀ x ∈ B, ∃ v ∈ g.B, ¬ G.Adj x v)
    (one : Demand f g d)
    (second : q ∈ g.E p ∨ y ∈ g.E p ∨ (Demand g f e ∧ d ≠ e ∧ G.Adj d e)) : False := by
  classical
  let k := q ∉ g.E p ∧ y ∉ g.E p
  have both (h : k) := (second.resolve_left h.1).resolve_left h.2
  let u := if k then e else d
  have cl : d = u ∨ G.Adj d u := by
    unfold u
    split
    next h => exact .inr (both h).2.2
    exact .inl rfl
  obtain ⟨R,c,a,b,old,hc,ia,ib,nf,ng⟩ := start m dis one.left rd k one (e := u)
    (fun h => by rw [show u = e from ite_eq_left h]; exact (both h).1)
    cl (fun h => by rw [show u = e from ite_eq_left h]; exact (both h).2.1)
  obtain ⟨H,h,inc,small,keep,good,ready,win⟩ := advance m hc dis
    ((f.keep a.hs a.hv).1.mono_right ia.1) ib True (fun _ => nf)
  have s := win trivial
  have init := ia.next inc keep small dis
  have endgame {T : Finset V} {w : V → ℕ} (ok : Good G w T) (sub : R ∪ g.block ⊆ T)
      (pr : Primed f T w) (sp : Spoiled f T w) : False := by
    obtain ⟨r,_,done⟩ := pr.finish m ok (.inl sp)
    apply no_good m.childMinimal
    exact done.mono (by
      have h := union_subset_union sub (Subset.refl f.block)
      rw [complete_set f g old] at h
      exact h)
  by_cases edge : y ∈ g.E p
  · have yo : y ∉ H := fun i => (mem_union.mp (init.1 i)).elim f.off_y a.noy
    obtain ⟨t,told,tgood⟩ := ready.finish m good (.inr ⟨y,edge,yo⟩)
    have it := init.next subset_union_left told (Subset.refl (H ∪ g.block)) dis
    obtain ⟨w,stay,ok⟩ := f.restore_y m tgood a.hs
      (fun x i n l => (f.keep a.hs a.hv).2 x i n (it.1 l))
    have j := subset_insert y (H ∪ g.block)
    have pr : Primed f (insert y (H ∪ g.block)) w :=
      ⟨disjoint_insert_right.mpr ⟨f.yT,(f.keep a.hs a.hv).1.mono_right it.1⟩,mem_insert_self ..,
        a,it.2.1.trans j,by rw [stay _ (it.2.1 a.smem),stay _ (it.2.1 a.vmem),it.2.2]⟩
    exact endgame ok ((union_subset_union inc (Subset.refl _)).trans j) pr
      ((s.next subset_union_left told).next j stay)
  obtain ⟨T,w,j,tiny,stay,ok,pr,sp⟩ := advance m good dis.symm ready.1 init k
    (fun h => (ng h).next inc keep small dis.symm)
  have gr := ready.next j stay tiny dis.symm
  have test : Spoiled g T w ∨ ∃ x ∈ g.E p, x ∉ T := by
    by_cases h : q ∈ g.E p
    · exact .inr ⟨q,h,disjoint_left.mp pr.1 f.tip⟩
    exact .inl (sp ⟨h,edge⟩)
  obtain ⟨t,told,tgood⟩ := gr.finish m ok test
  exact endgame tgood (union_subset_union (inc.trans j) (Subset.refl _))
    (pr.next subset_union_left told (Subset.refl (T ∪ g.block)) dis)
    ((s.next j stay).next subset_union_left told)

end BK9.V3.Direct
