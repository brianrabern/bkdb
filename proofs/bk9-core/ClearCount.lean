import ClearExit

/-! An unsuccessful search would have at most two starting rows
per wall, but every wall supplies six. -/
namespace Reopen.Door.Clear
open Finset Function Joint Relation
open scoped Classical
variable {W Q : Type} [Fintype W] [Fintype Q] {B : Net W Q} {f g : State W}
  {x : W} {q : Q} {n k : ℕ}

noncomputable def reached (B : Net W Q) (f : State W) :=
  univ.filter fun x => ∃ n g, Run B f n g x

noncomputable def active (B : Net W Q) (f : State W) :=
  univ.filter fun q => ∃ x ∈ reached B f, Meets B q x

omit [Fintype Q] in
noncomputable def arrival (m : q ∈ active B f) : First B f q := by
  have seen : ∃ n, ∃ g s, Run B f n g (B q s) := by
    obtain ⟨x,t,s,rfl⟩ := (mem_filter.mp m).2
    obtain ⟨n,g,w⟩ := (mem_filter.mp t).2
    exact ⟨n,g,s,w⟩
  let h := Nat.find_spec seen
  exact ⟨Nat.find seen,h.choose,h.choose_spec.choose,h.choose_spec.choose_spec,
    fun k g s w => Nat.find_min' seen ⟨g,s,w⟩⟩

theorem total (H : Stuck B f) :
    ∑ q ∈ active B f, #((reached B f).filter (Meets B q)) = #(reached B f) * 4 := by
  simp only [card_filter]
  rw [sum_comm]
  have inner (x) (m : x ∈ reached B f) : #((active B f).filter fun q => Meets B q x) = 4 := by
    have eq : (active B f).filter (fun q => Meets B q x) = univ.filter (fun q => Meets B q x) := by
      ext q
      simp only [mem_filter,mem_univ,true_and,and_iff_right_iff_imp]
      exact fun e => mem_filter.mpr ⟨mem_univ _,x,m,e⟩
    rw [eq]
    obtain ⟨_,_,p⟩ := (mem_filter.mp m).2
    exact (distinct H p).1
  calc
    _ = ∑ _x ∈ reached B f, 4 := sum_congr rfl fun x m => by
      simpa only [card_filter] using inner x m
    _ = _ := by simp

noncomputable def starts (B : Net W Q) (f : State W) := univ.filter (Root B f)

theorem cost (H : Stuck B f) : #(starts B f) ≤ 2 * #(walls B f) := by
  let A := active B f
  let Y := fun q => if m : q ∈ A ∧ ¬Wall (view B f q) then (exits (arrival m.1)).image (B q) else ∅
  have fresh (q) (m : q ∈ A) (r) (l : r ∈ A) (ne : r ≠ q)
      (le : (arrival m).age ≤ (arrival l).age) : Disjoint (Y q) (Y r) := by
    refine disjoint_left.mpr ?_
    intro x a b
    unfold Y at a b
    split at a
    · split at b
      · next j t =>
        obtain ⟨s,ms,rfl⟩ := mem_image.mp a
        obtain ⟨u,mu,e⟩ := mem_image.mp b
        exact (takeExit H (arrival m) ms).2.2 r ne t.2 (arrival l) le u e mu
      simp at b
    simp at a
  have dis : (↑A : Set Q).PairwiseDisjoint Y := by
    intro q m r l ne
    rcases le_total (arrival m).age (arrival l).age with h|h
    · exact fresh q m r l (Ne.symm ne) h
    exact (fresh r l q m ne h).symm
  have sub : A.biUnion Y ⊆ reached B f \ starts B f := by
    intro x a
    obtain ⟨q,m,t⟩ := mem_biUnion.mp a
    unfold Y at t
    split at t
    · next j =>
      obtain ⟨s,z,rfl⟩ := mem_image.mp t
      obtain ⟨run,free,_⟩ := takeExit H (arrival m) z
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,run⟩,fun u => ?_⟩
      exact (distinct H (.start _ (mem_filter.mp u).2)).2.1 q ⟨s,rfl⟩ (freeCut j.2 free)
    simp at t
  have inc : starts B f ⊆ reached B f := fun x m =>
    mem_filter.mpr ⟨mem_univ _,0,_,.start x (mem_filter.mp m).2⟩
  have bound := card_le_card sub
  rw [card_biUnion dis,card_sdiff_of_subset inc] at bound
  have localBound (q) (m : q ∈ A) :
      #((reached B f).filter (Meets B q)) ≤ 4 * #(Y q) + (if Wall (view B f q) then 8 else 0) := by
    by_cases w : Wall (view B f q)
    · rw [ite_eq_left w]
      have cover : (reached B f).filter (Meets B q) ⊆ univ.image (B q) := by
        intro x h
        obtain ⟨_,s,e⟩ := mem_filter.mp h
        exact mem_image.mpr ⟨s,mem_univ _,e⟩
      exact ((card_le_card cover).trans card_image_le).trans (by simp [Slot,C])
    have cover : (reached B f).filter (Meets B q) ⊆ (openSlots (view B f q)).image (B q) := by
      intro x h
      obtain ⟨z,s,e⟩ := mem_filter.mp h
      obtain ⟨n,g,w⟩ := (mem_filter.mp z).2
      exact mem_image.mpr ⟨s,mem_filter.mpr ⟨mem_univ _,w.openAt H e (by assumption)⟩,e⟩
    have v : q ∈ A ∧ ¬Wall (view B f q) := ⟨m,w⟩
    simp only [Y,dite_eq_left v,ite_eq_right w,Nat.add_zero,card_image_of_injective _ (H.simple q)]
    exact ((card_le_card cover).trans card_image_le).trans (price H (arrival m) w)
  have u := sum_le_sum localBound
  rw [sum_add_distrib,← mul_sum,total H] at u
  have eq : (∑ q ∈ A, if Wall (view B f q) then 8 else 0) =
      #(A.filter fun q => Wall (view B f q)) * 8 := by rw [← sum_filter]; simp
  rw [eq] at u
  have le : #(A.filter fun q => Wall (view B f q)) ≤ #(walls B f) :=
    card_le_card (filter_subset_filter _ (subset_univ _))
  have := card_le_card inc
  omega

omit [Fintype W] [Fintype Q] in
theorem wallCut {i a : C} (s : Solid B f q i a) (m : x ∈ panel B q i) :
    Near B (cut f x) q i a x :=
  ⟨m,by simp,fun y h n => (cutting _ _ _ n).trans (s y h)⟩

theorem supply (H : Stuck B f) : #(walls B f) * 6 ≤ #(starts B f) := by
  have pick (q) : ∃ i a, q ∈ walls B f → Solid B f q i a := by
    by_cases w : q ∈ walls B f
    · obtain ⟨i,a,t⟩ := wall_iff.mp (mem_filter.mp w).2
      exact ⟨i,a,fun _ => t⟩
    exact ⟨0,0,fun m => (w m).elim⟩
  choose i a solid using pick
  let D := fun q => panel B q (i q)
  have dis : (↑(walls B f) : Set Q).PairwiseDisjoint D := by
    intro q m r l ne
    refine disjoint_left.mpr ?_
    intro x u v
    have root : Root B f x := .inr ⟨q,_,_,solid q m,u⟩
    have live := (safeCut H.good x).live
    have no := nearVeto H.simple live (wallCut (solid q m) u)
    have other := nearVeto H.simple live (wallCut (solid r l) v)
    have eq := Option.some.inj ((solid q m x u).symm.trans (solid r l x v))
    rw [← eq] at other
    exact other ((distinct H (.start x root)).2.2 _ _ no r (Ne.symm ne))
  have sub : (walls B f).biUnion D ⊆ starts B f := by
    intro x h
    obtain ⟨q,m,n⟩ := mem_biUnion.mp h
    exact mem_filter.mpr ⟨mem_univ _,.inr ⟨q,_,_,solid q m,n⟩⟩
  have le := card_le_card sub
  rw [card_biUnion dis] at le
  simpa [D,panelSize H.simple] using le

theorem augment (S : Simple B) (degree : ∀ x, deg B x ≤ 4)
    (F : Live B f) (ne : ∃ x, Root B f x) :
    ∃ n g x a, Run B f n g x ∧ Safe B g (put g x a) := by
  by_contra! none
  have H : Stuck B f := ⟨S,degree,F,fun _ _ _ p a => none _ _ _ a p⟩
  obtain ⟨x,m⟩ := ne
  have pos : 0 < #(starts B f) := card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,m⟩⟩
  have := cost H
  have := supply H
  omega

end Reopen.Door.Clear
