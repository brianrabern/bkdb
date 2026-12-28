import AgreementReverse

/-! A conservation law can always be normalized at any one vertex. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest
open Reopen.Door.Clear.Tri Reopen.Door.Clear.Tri.Signed
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {T D A B : Finset V} {x v : V} {w f : V → ℤ}

omit [Fintype V] [DecidableRel G.Adj] in
theorem relocate (b : Balanced G w D) (eq : ∀ i ∈ D, w i = f i) : Balanced G f D := by
  induction b with
  | point x => exact .point _
  | block n c z => exact .block n c ((sum_congr rfl eq).symm.trans z)
  | cut p _ _ l r =>
    exact .cut p (l fun i m => eq i (p.sub m)) (r fun i m => eq i (p.rev.sub m))

def Rooted (G : SimpleGraph V) (D : Finset V) :=
  ∀ x ∈ D, ∀ a : ℤ, ∃ w : V → ℤ, Balanced G w D ∧ w x = a

omit [Fintype V] [DecidableRel G.Adj] in
theorem joinWeights (p : SplitAt G T A B v) (l : Rooted G A) (r : Rooted G B)
    (m : x ∈ A) (a : ℤ) : ∃ w : V → ℤ, Balanced G w T ∧ w x = a := by
  obtain ⟨f,b,k⟩ := l _ m a
  obtain ⟨g,c,e⟩ := r _ p.rev.mem (f v)
  refine ⟨fun i => if i ∈ A then f i else g i,.cut p (relocate b ?_) (relocate c ?_),by simp [m,k]⟩
  · exact fun i n => by simp [n]
  intro i n
  by_cases s : i ∈ A
  · have t : i ∈ A ∩ B := mem_inter.mpr ⟨s,n⟩
    rw [p.meet,mem_singleton] at t
    simp [t,e,p.mem]
  simp [s]

omit [DecidableRel G.Adj] in
theorem rooted (cn : ConnOn G T) : Rooted G T := by
  induction T using Finset.strongInduction with
  | H T ih =>
    by_cases two : TwoConnOn G T
    · intro i m a
      by_cases sz : 1 < T.card
      · obtain ⟨j,n,d⟩ := exists_mem_ne sz i
        refine ⟨fun u => (if u = i then a else 0) - (if u = j then a else 0),
          .block ⟨i,m⟩ two ?_,by simp [d.symm]⟩
        rw [sum_sub_distrib]
        simp [m,n]
      have eq : T = {i} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr m)
        (by rw [card_singleton]; omega)).symm
      rw [eq]
      exact ⟨fun _ => a,.point _,rfl⟩
    have ex : ¬∀ v ∈ T, ConnOn G (T.erase v) := fun a => two ⟨cn,a⟩
    unfold ConnOn at ex
    push Not at ex
    obtain ⟨v,m,x,a,y,b,d⟩ := ex
    have p := cutAt (G := G) m a
    have l : insert v (region G (T.erase v) x) ⊂ T := by
      refine ⟨p.sub,fun k => d (inRegion.mp ?_)⟩
      exact (mem_insert.mp (k (mem_erase.mp b).2)).resolve_left (mem_erase.mp b).1
    have r : T \ region G (T.erase v) x ⊂ T :=
      ⟨p.rev.sub,fun k => (mem_sdiff.mp (k (mem_erase.mp a).2)).2 (inRegion.mpr .refl)⟩
    have u := ih _ l (p.conn cn)
    have t := ih _ r (p.rev.conn cn)
    intro i k z
    rw [← p.join] at k
    rcases mem_union.mp k with n|n
    · exact joinWeights p u t n z
    exact joinWeights p.rev t u n z

theorem unitLoad (cn : ConnOn G D) (dx : degIn G D x = 1) :
    ∃ w : V → ℤ, Balanced G w D ∧ load G D w x = 1 := by
  obtain ⟨i,k⟩ := card_eq_one.mp (show #(anchors G D x) = 1 from dx)
  have m : i ∈ anchors G D x := by simp [k]
  obtain ⟨u,e⟩ := mem_anchors.mp m
  obtain ⟨w,b,v⟩ := rooted cn i u 1
  refine ⟨w,b,?_⟩
  rw [load,sum_eq_single_of_mem i u]
  · simp [e.symm,v]
  intro j n ne
  have no : ¬ G.Adj j x := fun g =>
    ne (mem_singleton.mp (k ▸ (mem_anchors.mpr ⟨n,g.symm⟩ : j ∈ anchors G D x)))
  simp [no]
end BK9.V3.Agreement
