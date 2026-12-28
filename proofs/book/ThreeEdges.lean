import Std

/-! # Settling conflicts by keeping a single outstanding debt

The source of an exchange spends a spare. The other group gains a
member who can never be high again while we respect that exchange.
Only the groups still capable of a conflict need to balance.
-/
namespace ThreeEdges

variable {S I : Type} [DecidableEq I]
    (bad : S → I → I → Prop)
    (fuel : S → Nat) (debt : S → I → Int)

/-- First resolve conflicts inside a group. Then put the debt at the
source of the next exchange, paying the old debt if it still matters. -/
theorem separation (symm : ∀ {s i k}, bad s i k → bad s k i)
    (swap : ∀ {s i k}, bad s i k → debt s i ≤ 0 →
      ∃ t, (∀ a b, bad t a b → bad s a b) ∧ fuel t < fuel s ∧ ∀ c,
        debt t c ≤ debt s c + (if c = i then 1 else 0) - (if c = k then 1 else 0))
    (start : S) (init : ∀ i, debt start i ≤ 0) :
    ∃ t, ∀ i k, ¬ bad t i k := by
  classical
  let clean (s : S) := ∀ i, ¬ bad s i i
  have first (s : S) (paid : ∀ i, debt s i ≤ 0) :
      ∃ t, clean t ∧ ∀ i, debt t i ≤ 0 := by
    induction s using (measure fuel).wf.induction with
    | h s ih =>
      by_cases done : clean s
      · exact ⟨s,done,paid⟩
      unfold clean at done
      simp only [Classical.not_forall, Classical.not_not] at done
      obtain ⟨i,e⟩ := done
      obtain ⟨t,_,lt,delta⟩ := swap e (paid i)
      exact ih t lt (fun c => by have := delta c; specialize paid c; omega)
  obtain ⟨r,inside,paid⟩ := first start init
  by_cases edge : ∃ i k, bad r i k
  case neg => exact ⟨r,fun i k e => edge ⟨i,k,e⟩⟩
  obtain ⟨w,_,_⟩ := edge
  let safe (s : S) (a : I) := ∀ i k, bad s i k → debt s i ≤ if i = a then 1 else 0
  have run (s : S) (a : I) (ok : clean s) (bound : safe s a) :
      ∃ t, ∀ i k, ¬ bad t i k := by
    induction s using (measure fuel).wf.induction generalizing a with
    | h s ih =>
      have take {i k} (e : bad s i k) (pay : debt s i ≤ 0)
          (other : ∀ c d, bad s c d → c ≠ k → debt s c ≤ 0) :
          ∃ t, ∀ i k, ¬ bad t i k := by
        obtain ⟨t,sub,lt,delta⟩ := swap e pay
        apply ih t lt i (fun c f => ok c (sub _ _ f))
        intro c d f
        have b := sub _ _ f
        have inc := delta c
        have h := bound c d b
        by_cases eq : c = k
        · rw [ite_eq_left eq] at inc
          omega
        have := other _ _ b eq
        omega
      by_cases live : ∃ i, bad s i a
      · obtain ⟨i,e⟩ := live
        have ne : i ≠ a := fun h => ok a (h ▸ e)
        exact take e (by simpa [ne] using bound i a e)
          (fun c d f h => by simpa [h] using bound c d f)
      have all (c d) (e : bad s c d) : debt s c ≤ 0 := by
        have ne : c ≠ a := fun h => live ⟨d,h ▸ symm e⟩
        simpa [ne] using bound c d e
      by_cases any : ∃ i k, bad s i k
      · obtain ⟨i,k,e⟩ := any
        exact take e (all i k e) (fun c d f _ => all c d f)
      exact ⟨s,fun i k e => any ⟨i,k,e⟩⟩
  exact run r w inside (fun i _ _ => by specialize paid i; split <;> omega)

/-- The kernel and density inequalities force every low to be counted. -/
theorem no_uncovered (H b n t lows d q : Nat)
    (large : 3 ≤ H) (collisions : d ≤ 2*b)
    (count : lows + d = 2*H + 3*b + q)
    (density : lows ≤ H + 2*b + n + 2)
    (kernel : 5*n + 4*b + 3*t + d < 2*(n+b+t) + lows)
    (triple : H = 3 → b ≤ 2 → t = 1) : q = 0 := by
  omega

#print axioms separation
#print axioms no_uncovered
end ThreeEdges
