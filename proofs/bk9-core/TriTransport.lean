import TriNinth

/-! A transposition on two adjacent highs survives arbitrary ordinary
slides avoiding the two highs, even through other high triangles. -/
namespace Reopen.Door.Clear.Tri
open SimpleGraph Finset Function
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q R U : Finset V} {x y z u v : V}

variable {f g : V → C} {i j k : V}

inductive Route (G : SimpleGraph V) (j k : V) (f : V → C) (x : V) :
    (V → C) → V → Prop
  | start : Route G j k f x f x
  | step {g a b} : Route G j k f x g a → b ≠ j → b ≠ k → Once G g a b →
      Route G j k f x (update g a (g b)) b

def Twins (G : SimpleGraph V) (f : V → C) (x j k : V) :=
  Hole G f x ∧ Hole G (f ∘ Equiv.swap j k) x ∧ x ≠ j ∧ x ≠ k

omit [Fintype V] [DecidableRel G.Adj] in
theorem Twins.symm (p : Twins G f x j k) : Twins G f x k j := by
  rw [Twins,Equiv.swap_comm]
  exact ⟨p.1,p.2.1,p.2.2.2,p.2.2.1⟩

theorem Twins.sees (p : Twins G f x j k) (bad : ¬G.Colorable 4) (low : G.degree x ≤ 4)
    (adj : G.Adj j k) (e : G.Adj x j) : G.Adj x k := by
  obtain ⟨z,h,d⟩ := allSeen bad p.2.1 (f j)
  have l := lowSlide bad p.1 low e
  have eq : Equiv.swap j k z = j := by
    by_cases a : z = k
    · simp [a]
    by_cases b : z = j
    · have q : f k = f j := by simpa [b] using d
      exact (p.1 _ p.2.2.1.symm _ p.2.2.2.symm adj q.symm).elim
    rw [Equiv.swap_apply_of_ne_of_ne b a]
    exact l.2 _ h (by simpa [Equiv.swap_apply_of_ne_of_ne b a] using d)
  have same := (Equiv.swap j k).injective (eq.trans (Equiv.swap_apply_right j k).symm)
  exact same ▸ h


theorem Twins.follows (p : Twins G f x j k) (bad : ¬G.Colorable 4) (T : Triple G Q)
    (cap : Cap G) (mj : j ∈ Q) (mk : k ∈ Q) (d : j ≠ k)
    (path : Route G j k f x g y) : Twins G g y j k := by
  induction path with
  | start => exact p
  | @step g a b _ bj bk s ih =>
    have aj := ih.2.2.1
    have ak := ih.2.2.2
    have P : Once G (g ∘ Equiv.swap j k) a b := by
      by_cases low : G.degree a ≤ 4
      · exact lowSlide bad ih.2.1 low s.1
      have high : G.degree a = 5 := by have := cap a; omega
      have same (c) (l : c ∈ Q) (e : G.Adj a c) : a ∈ Q := T.closed c l a high e.symm
      refine ⟨s.1,fun w e eq => ?_⟩
      simp only [comp_apply,Equiv.swap_apply_of_ne_of_ne bj bk] at eq
      have wj : w ≠ j := by
        rintro rfl
        rw [Equiv.swap_apply_left] at eq
        exact bk (s.2 k (T.clique (same _ mj e) mk ak) eq).symm
      have wk : w ≠ k := by
        rintro rfl
        rw [Equiv.swap_apply_right] at eq
        exact bj (s.2 j (T.clique (same _ mk e) mj aj) eq).symm
      exact s.2 _ e (by simpa only [Equiv.swap_apply_of_ne_of_ne wj wk] using eq)
    refine ⟨s.slide ih.1,?_,bj,bk⟩
    have eq : (update g a (g b)) ∘ Equiv.swap j k =
        update (g ∘ Equiv.swap j k) a ((g ∘ Equiv.swap j k) b) := by
      funext z
      by_cases l : z = a
      · subst z
        simp [Equiv.swap_apply_of_ne_of_ne aj ak,Equiv.swap_apply_of_ne_of_ne bj bk]
      have n : Equiv.swap j k z ≠ a := fun e =>
        l ((Equiv.swap j k).injective (e.trans (Equiv.swap_apply_of_ne_of_ne aj ak).symm))
      rw [update_of_ne l,comp_apply,update_of_ne n]; rfl
    rw [eq]
    exact P.slide ih.2.1

theorem Twins.lowPath (p : Twins G f x j k) (bad : ¬G.Colorable 4) (T : Triple G Q)
    (cap : Cap G) (mj : j ∈ Q) (mk : k ∈ Q) (d : j ≠ k)
    (lx : G.degree x ≤ 4) (ly : G.degree y ≤ 4)
    (path : (lows G).Reachable ⟨x,lx⟩ ⟨y,ly⟩) : G.Adj y j ↔ G.Adj y k := by
  have reach (w : Rows G) (r : (lows G).Reachable ⟨x,lx⟩ w) :
      ∃ g, Route G j k f x g w.val := by
    rw [reachable_iff_reflTransGen] at r
    induction r with
    | refl => exact ⟨_,.start⟩
    | @tail a b _ e ih =>
      obtain ⟨g,w⟩ := ih
      have hi (u) (l : u ∈ Q) : b.val ≠ u := by
        intro eq
        have := b.property
        rw [eq,T.high _ l] at this
        omega
      have h := p.follows bad T cap mj mk d w
      exact ⟨_,w.step (hi j mj) (hi k mk) (lowSlide bad h.1 a.property (show G.Adj a.val b.val from e))⟩
  obtain ⟨g,r⟩ := reach _ path
  have t := p.follows bad T cap mj mk d r
  exact ⟨t.sees bad ly (T.clique mj mk d),t.symm.sees bad ly (T.clique mk mj d.symm)⟩

end Reopen.Door.Clear.Tri
