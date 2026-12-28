import AgreementAvoid

/-! In three uncolorable degree-list assignments differing only on two
colors, the first assignment cannot be the odd one out just once. -/
namespace BK9.V3.Agreement.Column
open Finset SimpleGraph GallaiForest
open Reopen.Door.Clear.Tri Reopen.Door.Clear.Tri.Signed
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D A B : Finset V} {i j v : V} {L M N : V → Finset ℕ} {a b : ℕ}

def Fixed (D : Finset V) (L M : V → Finset ℕ) (a b : ℕ) :=
  ∀ i ∈ D, ∀ k : ℕ, k ≠ a → k ≠ b → (k ∈ L i ↔ k ∈ M i)

def oddAt (a : ℕ) (L M N : V → Finset ℕ) (i : V) :=
  ¬ (a ∈ L i ↔ a ∈ M i) ∧ (a ∈ M i ↔ a ∈ N i)

theorem Fixed.side (f : Fixed D L M a b) (s : Stuck G D L) (t : Stuck G D M)
    (c : ConnOn G D) (p : SplitAt G D A B v) :
    Fixed A (restrictAt G A L v) (restrictAt G A M v) a b := by
  intro i m k ka kb
  by_cases e : i = v
  · subst i
    by_contra no
    have n : count A (restrictAt G A L v) (restrictAt G A M v) k = 1 := by
      rw [count,← add_sum_erase _ _ m]
      have eq : (∑ j ∈ A.erase v, bit (restrictAt G A L v) (restrictAt G A M v) k j) = 0 := by
        apply sum_eq_zero
        intro j l
        obtain ⟨d,u⟩ := mem_erase.mp l
        simp [bit,restrictAt,d,f j (p.sub u) k ka kb]
      rw [eq,add_zero,bit,ite_eq_right no]
    have := (sharp (s.side p c) (t.side p c) (p.conn c) k (.inl n)).1
    omega
  simpa [restrictAt,e] using f i (p.sub m) k ka kb

omit [Fintype V] in
theorem Fixed.switch (f : Fixed D L M a b) (s : Stuck G D L) (t : Stuck G D M)
    (c : ConnOn G D) (m : i ∈ D) (_ne : a ≠ b) (l : a ∈ L i) (r : a ∉ M i) :
    b ∈ M i := by
  by_contra no
  have sub : M i ⊆ L i := fun k n =>
    (f i m k (fun e => r (e ▸ n)) (fun e => no (e ▸ n))).mpr n
  have eq := eq_of_subset_of_card_le sub (by rw [s.value i c m,t.value i c m])
  exact r (eq.symm ▸ l)

theorem shift (s : Stuck G D L) (t : Stuck G D M) (u : Stuck G D N)
    (f : Fixed D L M a b) (g : Fixed D M N a b) (ne : a ≠ b)
    (c : ConnOn G D) (p : SplitAt G D A B v)
    : (oddAt a L M N v →
        oddAt a (restrictAt G A L v) (restrictAt G A M v) (restrictAt G A N v) v ∨
        oddAt a (restrictAt G B L v) (restrictAt G B M v) (restrictAt G B N v) v) ∧
      (oddAt a (restrictAt G A L v) (restrictAt G A M v) (restrictAt G A N v) v →
        oddAt a L M N v ∨
        oddAt a (restrictAt G B L v) (restrictAt G B M v) (restrictAt G B N v) v) := by
  have sw {P Q} (w : Stuck G D P) (z : Stuck G D Q) (k : Fixed D P Q a b)
      {Y Z} (q : SplitAt G D Y Z v) :
      a ∈ blocked G Y P v → a ∉ blocked G Y Q v → b ∈ blocked G Y Q v := by
    simpa only [restrictAt,Function.update_self] using
      (k.side w z c q).switch (w.side q c) (z.side q c) (q.conn c) q.mem ne
  have rev {P Q} (k : Fixed D P Q a b) : Fixed D Q P a b :=
    fun i m j d e => (k i m j d e).symm
  have both {P Q} (w : Stuck G D P) (z : Stuck G D Q) (k : Fixed D P Q a b) :
      (a ∈ blocked G A P v → a ∉ blocked G A Q v → b ∈ blocked G A Q v) ∧
      (a ∈ blocked G B P v → a ∉ blocked G B Q v → b ∈ blocked G B Q v) :=
    ⟨sw w z k p,sw w z k p.rev⟩
  have data {P} (w : Stuck G D P) :
      (a ∈ P v ↔ a ∈ blocked G A P v ∨ a ∈ blocked G B P v) ∧
      (a ∈ blocked G A P v → a ∉ blocked G B P v) ∧
      (b ∈ blocked G A P v → b ∉ blocked G B P v) := by
    have d := (exactSplit p c w.room w.no).1
    exact ⟨by rw [← partition p w.no,mem_union],fun m => disjoint_left.mp d m,
      fun m => disjoint_left.mp d m⟩
  have := data s
  have := data t
  have := data u
  have := both s t f
  have := both t s (rev f)
  have := both t u g
  have := both u t (rev g)
  have h : Fixed D L N a b := fun i m j r k => (f i m j r k).trans (g i m j r k)
  have := both s u h
  have := both u s (rev h)
  simp only [oddAt,restrictAt,Function.update_self]
  grind only
end BK9.V3.Agreement.Column
