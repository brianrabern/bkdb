import TriGuard

/-! First contact detects two protected ports. -/
namespace Reopen.Door.Clear.Tri
open SimpleGraph Finset Function BK9 BK9.GallaiForest
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q R U : Finset V} {x y z u v i j k r : V} {f g : V → C} {n : ℕ}


def At (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → C) (r : V) (Q : Finset V) (n : ℕ) :=
  ∃ i ∈ Q, ∃ g, Trace G f r n g i

theorem approached (H : Search G f r) (T : Triple G Q) (p : Trace G f r n g i) (m : i ∈ Q) :
    ∃ t < n, ∃ x, Touch G Q x ∧ ∃ w, Trace G f r t w x := by
  induction p with
  | start => exact (T.off H.low m).elim
  | @step n g x y path s _ ih =>
    by_cases l : x ∈ Q
    · obtain ⟨t,b,e⟩ := ih l
      exact ⟨t,by omega,e⟩
    exact ⟨n,by omega,x,⟨l,y,m,s.1.symm⟩,g,path⟩

theorem routeBefore (p : Trace G f r n g x) (mj : j ∈ Q) (mk : k ∈ Q)
    (before : ∀ t, At G f r Q t → n ≤ t) (off : x ∉ Q) :
    Route G j k f r g x := by
  induction p with
  | start => exact .start
  | @step n w a b path s _ ih =>
    have prev : a ∉ Q := fun l => (Nat.not_succ_le_self _ (before n ⟨a,l,w,path⟩))
    exact (ih (fun t h => (Nat.le_succ _).trans (before t h)) prev).step
      (fun e => off (e.symm ▸ mj)) (fun e => off (e.symm ▸ mk)) s

theorem excluded (H : Search G f r) (T : Triple G Q) (mj : j ∈ Q) (mk : k ∈ Q)
    (d : j ≠ k) (tw : Twins G f r j k) (p : Route G j k f r g x)
    (n : x ∉ Q) (e : G.Adj j x) : False := by
  have h := tw.follows H.bad T H.cap mj mk d p
  have l := T.low H.cap ⟨n,j,mj,e⟩
  exact d (H.single Q T p.slides n j mj k mk e (h.sees H.bad l (T.clique mj mk d) e.symm).symm)

theorem untouched (p : Trace G f r n g x) (q : Touch G Q y)
    (first : ∀ t z w, Trace G f r t w z → Touch G Q z → n ≤ t) :
    g y = f y := by
  induction p with
  | start => rfl
  | @step n w a b path _ _ ih =>
    have ne : y ≠ a := by
      rintro rfl
      exact Nat.not_succ_le_self _ (first n y w path q)
    rw [update_of_ne ne]
    exact ih fun t z v l e => (Nat.le_succ _).trans (first _ z v l e)

theorem highOld (p : Trace G f r n g x) (m : i ∈ Q)
    (before : ∀ t, At G f r Q t → n ≤ t) : g i = f i := by
  induction p with
  | start => rfl
  | @step n w a b path _ _ ih =>
    have ne : i ≠ a := by
      rintro rfl
      exact Nat.not_succ_le_self _ (before n ⟨i,m,w,path⟩)
    rw [update_of_ne ne]
    exact ih fun t e => (Nat.le_succ _).trans (before t e)

theorem buildMark (H : Search G f r) (quiet : Quiet G f r Q) (T : Triple G Q) (p : Trace G f r n g x)
    (out : x ∉ Q) (mi : i ∈ Q) (e : G.Adj i x) (mj : j ∈ Q) (mk : k ∈ Q)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (first : ∀ t z w, Trace G f r t w z → Touch G Q z → n ≤ t) :
    ∃ y b, Mark G f r Q j y b := by
  have before (t) (a : At G f r Q t) : n ≤ t := by
    obtain ⟨v,l,w,s⟩ := a
    obtain ⟨d,sm,z,h,u,tr⟩ := approached H T s l
    exact (first d z u tr h).trans sm.le
  let w := update g x (g i)
  have h : Hole G w i := (lowSlide H.bad (p.hole H) (T.low H.cap ⟨out,i,mi,e⟩) e.symm).slide (p.hole H)
  have thin := quiet i mi p.slides out e.symm
  have old (a) (l : a ∈ Q) : w a = f a :=
    (update_of_ne (show a ≠ x by rintro rfl; contradiction) (g i) g).trans (highOld p l before)
  have same (a) (l : a ∈ Q) (d : a ≠ i) (z) (nz : z ∉ Q) (s : G.Adj a z) :
      w z = f z := by
    have ne : z ≠ x := by rintro rfl; exact d (H.single Q T p.slides nz _ l _ mi s e)
    exact (update_of_ne ne (g i) g).trans (untouched p ⟨nz,a,l,s⟩ first)
  have tw : Twins G f r j k := by
    refine ⟨H.hole,?_,fun eq => T.off H.low (eq.symm ▸ mj),fun eq => T.off H.low (eq.symm ▸ mk)⟩
    have arm (a) (l : a ∈ Q) (z) (nz : z ∉ Q) (nr : z ≠ r) (s : G.Adj a z) :
        f (Equiv.swap j k a) ≠ f (Equiv.swap j k z) := by
      rw [Equiv.swap_apply_of_ne_of_ne (show z ≠ j by rintro rfl; contradiction)
        (show z ≠ k by rintro rfl; contradiction)]
      by_cases d : a = i
      · subst a
        rw [Equiv.swap_apply_of_ne_of_ne ij ik]
        exact H.hole _ (by rintro rfl; exact T.off H.low l) _ nr s
      have safe := spare_iff.mp (thin.outside l nz s)
      rw [← same a l d z nz s,Equiv.swap_apply_def]
      split
      · rw [← old k mk]; exact safe _ mk ik.symm
      split
      · rw [← old j mj]; exact safe _ mj ij.symm
      rw [← old a l]; exact safe _ l d
    have stay (a) (l : a ∈ Q) : Equiv.swap j k a ∈ Q := by
      rw [Equiv.swap_apply_def]; split_ifs <;> assumption
    intro a ar b br s
    simp only [comp_apply]
    by_cases l : a ∈ Q
    · by_cases u : b ∈ Q
      · exact H.hole _ (fun eq => T.off H.low (eq ▸ stay _ l))
          _ (fun eq => T.off H.low (eq ▸ stay _ u))
          (T.clique (stay _ l) (stay _ u) ((Equiv.swap j k).injective.ne s.ne))
      exact arm a l b u br s
    by_cases u : b ∈ Q
    · exact (arm b u a l ar s.symm).symm
    have fix (z) (a : z ∉ Q) : Equiv.swap j k z = z :=
      Equiv.swap_apply_of_ne_of_ne (fun eq => a (eq.symm ▸ mj)) (fun eq => a (eq.symm ▸ mk))
    rw [fix _ l,fix _ u]
    exact H.hole a ar b br s
  obtain ⟨a,b,c,ab,ac,bc,eq⟩ := card_eq_three.mp (show #(Rest G Q j) = 3 from T.outside mj)
  have pair : #((Rest G Q j).image f) = 2 := by
    have colors : (Rest G Q j).image f = (Rest G Q j).image w := by
      apply image_congr
      intro z n
      obtain ⟨l,nz⟩ := mem_sdiff.mp n
      exact (same j mj ij.symm z nz ((mem_neighborFinset ..).mp l)).symm
    rw [colors,thin j mj,spare_size T mi h]
  unfold Mark
  rw [eq] at pair ⊢
  simp only [image_insert,image_singleton] at pair
  by_cases l : f a = f b
  · have d : f c ≠ f a := by intro t; simp [t,l] at pair
    exact ⟨c,f a,mj,⟨k,mk,jk,tw⟩,by simp,d,by simp [ac,bc,l]⟩
  by_cases r : f a = f c
  · exact ⟨b,f a,mj,⟨k,mk,jk,tw⟩,by simp,Ne.symm l,by simp [ab,bc.symm,r]⟩
  have q : f b = f c := by
    by_contra d
    rw [card_eq_three.mpr ⟨_,_,_,l,r,d,rfl⟩] at pair
    contradiction
  exact ⟨a,f b,mj,⟨k,mk,jk,tw⟩,by simp,l,by simp [ab.symm,ac.symm,q]⟩


structure Entry (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → C) (r : V)
    (Q : Finset V) where
  T : Triple G Q
  n : ℕ
  g : V → C
  i : V
  mi : i ∈ Q
  trace : Trace G f r n g i
  least : ∀ t, At G f r Q t → n ≤ t

theorem Entry.thin (A : Entry G f r Q) (H : Search G f r) (quiet : Quiet G f r Q) : Thin G Q A.g A.i := by
  obtain ⟨T,n,g,i,m,p,b⟩ := A
  cases p with
  | start => exact (T.off H.low m).elim
  | @step n g x y w s _ =>
    have out : x ∉ Q := fun l => Nat.not_succ_le_self n (b n ⟨x,l,g,w⟩)
    exact quiet _ m w.slides out s.1

theorem Entry.fixed (A : Entry G f r Q) (H : Search G f r) (mk : k ∈ Q) (ne : A.i ≠ k) :
    ¬Twins G f r A.i k := by
  intro tw
  obtain ⟨T,n,g,i,m,p,b⟩ := A
  cases p with
  | start => exact T.off H.low m
  | @step n g x y w s _ =>
    have out : x ∉ Q := fun l => Nat.not_succ_le_self n (b n ⟨x,l,g,w⟩)
    exact excluded H T m mk ne tw (routeBefore w m mk
      (fun t h => (Nat.le_succ _).trans (b t h)) out) out s.1.symm

theorem Entry.mark (A : Entry G f r Q) (H : Search G f r) (quiet : Quiet G f r Q) (mj : j ∈ Q) (d : j ≠ A.i) :
    ∃ y b, Mark G f r Q j y b := by
  classical
  obtain ⟨a,_,x,h,g,w⟩ := approached H A.T A.trace A.mi
  have ex : ∃ t, ∃ x g, Trace G f r t g x ∧ Touch G Q x := ⟨a,x,g,w,h⟩
  obtain ⟨z,v,p,o,u,l,e⟩ := Nat.find_spec ex
  have first (t z w) (q : Trace G f r t w z) (r : Touch G Q z) :=
    Nat.find_min' ex ⟨z,w,q,r⟩
  obtain ⟨b,c,bc,eq⟩ := card_eq_two.mp
    (show #(Q.erase u) = 2 by rw [card_erase_of_mem l,A.T.size])
  have mb := mem_erase.mp (show b ∈ Q.erase u by simp [eq])
  have mc := mem_erase.mp (show c ∈ Q.erase u by simp [eq])
  have mark (k) (mk : k ∈ Q) (ku : k ≠ u) : ∃ y b, Mark G f r Q k y b := by
    have r : k ∈ Q.erase u := mem_erase.mpr ⟨ku,mk⟩
    rw [eq] at r
    rcases mem_insert.mp r with rfl|q
    · exact buildMark H quiet A.T p o l e mb.2 mc.2 mb.1.symm mc.1.symm bc first
    have := mem_singleton.mp q
    subst k
    exact buildMark H quiet A.T p o l e mc.2 mb.2 mc.1.symm mb.1.symm bc.symm first
  have same : A.i = u := by
    by_contra no
    obtain ⟨_,_,_,⟨k,mk,n,t⟩,_⟩ := mark _ A.mi no
    exact A.fixed H mk n t
  exact mark j mj (same ▸ d)

end Reopen.Door.Clear.Tri
