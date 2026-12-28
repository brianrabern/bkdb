import RainbowWall

/-! Counting fixed contacts at a simultaneous minimum. -/
namespace Reopen.Door
open Finset Function Relation Joint
open scoped Classical

variable {W Q : Type} [Fintype W] [Fintype Q] {B : Net W Q} {f : State W}
  {q : Q} {x : W} {i a : C}

noncomputable def fixedRows (B : Net W Q) (f : State W) (q : Q) :=
  ((univ.filter fun k => ¬Mobile (view B f q) k) ×ˢ (univ : Finset Bool)).image (B q)

noncomputable def load (B : Net W Q) (f : State W) (x : W) :=
  #(univ.filter fun q => x ∈ fixedRows B f q)

omit [Fintype W] [Fintype Q] in
theorem room (live : Live B f) (q : Q) :
    #(fixedRows B f q) + (if Wall (view B f q) then 2 else 0) ≤ 4 := by
  obtain ⟨π,ok⟩ := live q
  have le : #(fixedRows B f q) ≤
      #(univ.filter fun k => ¬Mobile (view B f q) k) * 2 :=
    card_image_le.trans (by rw [card_product,card_univ,Fintype.card_bool])
  split
  · next wall =>
    obtain ⟨l,b,t⟩ := wall
    have sub : (univ.filter fun k => ¬Mobile (view B f q) k) ⊆ {l} := by
      intro k m
      apply mem_singleton.mpr
      by_contra kl
      obtain ⟨j,_,out⟩ := exists_mem_notMem_of_card_lt_card
        (show #({k,l} : Finset C) < #(univ : Finset C) by simp [kl,C])
      simp only [mem_insert,mem_singleton,not_or] at out
      have flip : Legal (view B f q) (π ∘ Equiv.swap k j) := by
        refine ⟨ok.1.comp (Equiv.swap _ _).injective,?_⟩
        rintro ⟨u,d⟩
        change view B f q (u,d) ≠ some (π (Equiv.swap k j u))
        by_cases e : u = k
        · subst u; rw [Equiv.swap_apply_left,t k kl d,← t j out.2 d]; exact ok.2 (j,d)
        by_cases h : u = j
        · subst u; rw [Equiv.swap_apply_right,t j out.2 d,← t k kl d]; exact ok.2 (k,d)
        rw [Equiv.swap_apply_of_ne_of_ne e h]
        exact ok.2 (u,d)
      exact (mem_filter.mp m).2 ⟨_,_,ok,flip,by simp [ok.1.eq_iff,Ne.symm out.1]⟩
    have h := card_le_card sub
    rw [card_singleton] at h
    omega
  obtain ⟨U,size,_,move⟩ := Fork.mobile (choices _ _) (diag ok) (wide ok)
  have sub : (univ.filter fun k => ¬Mobile (view B f q) k) ⊆ univ \ U := by
    intro k m
    refine mem_sdiff.mpr ⟨mem_univ _,fun h => ?_⟩
    obtain ⟨σ,inj,fit,ne⟩ := move k h
    exact (mem_filter.mp m).2 ⟨_,π ∘ σ,ok,⟨ok.1.comp inj,fun s => (mem_filter.mp (fit s.1)).2 s.2⟩,
      fun e => ne (ok.1 e.symm)⟩
  have u := card_le_card sub
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at u
  omega

theorem demand (H : Minimum B f) (solid : Solid B f q i a) (m : x ∈ panel B q i)
    (hard : ¬CanMove B f x) : 3 ≤ load B f x := by
  choose p ok using H.live
  let T := univ.filter fun r => x ∈ fixedRows B f r
  let c (l : Q) := if h : Meets B l x then p l h.choose.1 else 0
  have cover : univ.erase a ⊆ T.image c := by
    intro d n
    obtain ⟨r,_,s,e,t⟩ := forced H solid m hard d (mem_erase.mp n).1
    have h : Meets B r x := ⟨s,e⟩
    have same := H.simple r (h.choose_spec.trans e.symm)
    have pin : ¬Mobile (view B f r) s.1 := by
      rintro ⟨π,ρ,g,l,ne⟩
      exact ne ((t π g).trans (t ρ l).symm)
    refine mem_image.mpr ⟨r,mem_filter.mpr ⟨mem_univ _,mem_image.mpr ⟨s,?_,e⟩⟩,?_⟩
    · exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,pin⟩,mem_univ _⟩
    simpa [c,h,same] using t (p r) (ok r)
  have := (card_le_card cover).trans card_image_le
  simpa [T,C,load] using this

theorem blankLoad (H : Search B f) (e : f x = none) : 4 ≤ load B f x := by
  rw [← H.exactDeg x]
  apply card_le_card
  intro r m
  obtain ⟨s,t⟩ := (mem_filter.mp m).2
  exact mem_filter.mpr ⟨mem_univ _,mem_image.mpr ⟨s,mem_product.mpr
    ⟨mem_filter.mpr ⟨mem_univ _,pinned H (.start x e) t⟩,mem_univ _⟩,t⟩⟩

theorem count (H : Minimum B f) (rigid : ∀ q ∈ walls B f, Rigid B f q) :
    4 + 17 * #(walls B f) ≤ 4 * Fintype.card Q := by
  have pick (q) : ∃ i a z, q ∈ walls B f →
      Solid B f q i a ∧ z ∈ panel B q i ∧ ∀ x ∈ panel B q i, x ≠ z → ¬CanMove B f x := by
    by_cases h : q ∈ walls B f
    · obtain ⟨i,a,z,t⟩ := rigid q h
      exact ⟨i,a,z,fun _ => t⟩
    exact ⟨0,0,B q (0,true),fun m => (h m).elim⟩
  choose i a z t using pick
  let D := fun q => (panel B q (i q)).erase (z q)
  let U := (walls B f).biUnion D
  have dis : (↑(walls B f) : Set Q).PairwiseDisjoint D := by
    intro q m r n ne
    exact (apart H (t q m).1 (t r n).1 (Ne.symm ne)).mono
      (erase_subset _ _) (erase_subset _ _)
  have size : #U = #(walls B f) * 5 := by
    unfold U
    rw [card_biUnion dis]
    have term (q) (m : q ∈ walls B f) : #(D q) = 5 := by
      unfold D
      rw [card_erase_of_mem (t q m).2.1,panelSize H.simple]
    rw [sum_congr rfl term]; simp
  obtain ⟨w,mw⟩ := card_pos.mp (show 0 < #(holes f) from H.one.symm ▸ Nat.zero_lt_one)
  have e := (mem_filter.mp mw).2
  have out : w ∉ U := by
    intro h
    obtain ⟨q,m,n⟩ := mem_biUnion.mp h
    have := (t q m).1 _ (mem_erase.mp n).2
    rw [e] at this; contradiction
  have low : 4 + #U * 3 ≤ ∑ x, load B f x := by
    apply le_trans _ (sum_le_sum_of_subset (subset_univ (insert w U)))
    rw [sum_insert out]
    refine Nat.add_le_add (blankLoad H.toSearch e) ?_
    calc
      _ = ∑ _x ∈ U, 3 := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro x h
        obtain ⟨q,m,n⟩ := mem_biUnion.mp h
        obtain ⟨ne,p⟩ := mem_erase.mp n
        exact demand H (t q m).1 p ((t q m).2.2 x p ne)
  have eq : ∑ x, load B f x = ∑ q, #(fixedRows B f q) := by
    simp only [load,card_filter]
    rw [sum_comm]
    simp
  have upper := sum_le_sum (s := univ) (fun q _ => room H.live q)
  rw [sum_add_distrib,← sum_filter,← eq] at upper
  simp at upper
  rw [size] at low
  unfold walls at *
  omega

theorem small (simpB : Simple B) (degree : ∀ x, deg B x = 4)
    {p : Witness Q} (inj : ∀ q, Injective (p q)) (one : #(bad B p p) = 1)
    (few : Fintype.card Q ≤ 9) :
    ∃ r, ReflTransGen (High B 1) p r ∧ bad B r r = ∅ := by
  obtain ⟨r,path,done|⟨_,g,_,H,rigid⟩⟩ := splitRainbow simpB degree inj one
  · exact ⟨r,path,done⟩
  have many : 2 ≤ #(walls B g) := (twoWalls H.toSearch).trans
    (card_le_card (filter_subset_filter _ (subset_univ _)))
  have := count H rigid
  omega

end Reopen.Door
