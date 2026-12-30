import BoundarySeparation

/-! # Reading a cancelled weight as a path in the low component

The sign of a path is (-1) to its length. The only concatenations
we need have a cut vertex at the join. In particular all the paths
in this definition are induced, and have no repeated vertex. -/
namespace ThreeEdges.Boundary
open Function Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest ThreeEdges.Fours ThreeEdges.Bits
open scoped Classical
variable {V T : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D H S L : Finset V} {x y : V} {w : V → ℤ} {a : ℕ} {c : V → Colour}

variable {A B : Finset V} {z : V} {s r : ℤ}

inductive Route (G : SimpleGraph V) : Finset V → V → V → ℤ → Prop
| zero {U x} : x ∈ U → Route G U x x 1
| edge {U x y} : x ∈ U → y ∈ U → G.Adj x y → Route G U x y (-1)
| lift {U W x y r} : U ⊆ W → Route G U x y r → Route G W x y r
| join {U A B x z y r s} : SplitAt G U A B z → Route G A x z r →
    Route G B z y s → Route G U x y (r*s)

omit [DecidableRel G.Adj] in
theorem Route.sign (h : Route G D x y s) : s = 1 ∨ s = -1 := by
  induction h with
  | zero => simp
  | edge => simp
  | lift _ _ h => exact h
  | join _ _ _ h k => rcases h with rfl|rfl <;> rcases k with rfl|rfl <;> decide

omit [DecidableRel G.Adj] in
theorem Balanced.rescale (b : Balanced G w D) (f : V → ℤ) (k : ℤ)
    (h : ∀ v ∈ D, f v = k * w v) : Balanced G f D := by
  induction b with
  | point x => exact .point x
  | block ne t z =>
    exact .block ne t (by rw [sum_congr rfl h,← mul_sum,z,mul_zero])
  | cut p _ _ l r =>
    exact .cut p (l fun v i => h v (p.sub i)) (r fun v i => h v (p.rev.sub i))

def Rooted (G : SimpleGraph V) (D : Finset V) :=
  ∀ x ∈ D, ∃ w : V → ℤ, Balanced G w D ∧ w x = 1 ∧
    ∀ y ∈ D, w y ≠ 0 → Route G D x y (w y)

omit [DecidableRel G.Adj] in
theorem rooted_join (p : SplitAt G D A B z) (l : Rooted G A) (r : Rooted G B) (i : x ∈ A) :
    ∃ w : V → ℤ, Balanced G w D ∧ w x = 1 ∧
      ∀ y ∈ D, w y ≠ 0 → Route G D x y (w y) := by
  obtain ⟨f,b,u,h⟩ := l x i
  obtain ⟨g,t,v,k⟩ := r z p.rev.mem
  let a (y) := if y ∈ A then f y else f z * g y
  have left (y) (m : y ∈ A) : a y = f y := ite_eq_left m
  have right (y) (m : y ∈ B) : a y = f z * g y := by
    by_cases j : y ∈ A
    · have e := mem_inter.mpr ⟨j,m⟩
      rw [p.meet,mem_singleton] at e
      rw [left y j,e,v,mul_one]
    exact ite_eq_right j
  refine ⟨a,.cut p (b.rescale a 1 (by simpa using left)) (t.rescale a (f z) right),
    (left _ i).trans u,fun y m n => ?_⟩
  rw [← p.join] at m
  rcases mem_union.mp m with j|j
  · rw [left y j] at n ⊢
    exact .lift p.sub (h y j n)
  rw [right y j] at n ⊢
  exact .join p (h z p.mem (left_ne_zero_of_mul n)) (k y j (right_ne_zero_of_mul n))

omit [DecidableRel G.Adj] in
theorem rooted (cn : ConnOn G D) (ne : D.Nonempty) : Rooted G D := by
  induction decompose cn ne with
  | point v =>
    intro x m
    refine ⟨fun _ => 1,.point _,rfl,fun y j _ => ?_⟩
    rw [mem_singleton.mp m,mem_singleton.mp j]; exact .zero (mem_singleton_self _)
  | @block U a b _ =>
    intro x i
    by_cases h : ∃ y ∈ U, G.Adj x y
    · obtain ⟨y,j,e⟩ := h
      let w (z : V) : ℤ := (if z = x then 1 else 0) - (if z = y then 1 else 0)
      refine ⟨w,.block a b (by simp [w,sum_sub_distrib,i,j]),by simp [w,e.ne],fun z m n => ?_⟩
      by_cases k : z = x
      · subst z; simp [w,e.ne]; exact .zero i
      have l : z = y := by by_contra l; simp [w,l,k] at n
      subst z; simp [w,e.ne.symm]; exact .edge i j e
    have eq : U = {x} := eq_singleton_iff_unique_mem.mpr ⟨i,fun y j => by
      have path := b.1 x i y j
      induction path with
      | refl => rfl
      | tail q e ih => exact (h ⟨_,e.2,ih (Reach.mem q i) ▸ e.1⟩).elim⟩
    subst U
    exact ⟨fun _ => 1,.point _,rfl,fun y j _ => by
      rw [mem_singleton.mp j]; exact .zero (mem_singleton_self _)⟩
  | @cut U A B z p l r a b =>
    intro x m
    rw [← p.join] at m
    rcases mem_union.mp m with i|i
    · exact rooted_join p (a l.conn ⟨z,p.mem⟩) (b r.conn ⟨z,p.rev.mem⟩) i
    exact rooted_join p.rev (b r.conn ⟨z,p.rev.mem⟩) (a l.conn ⟨z,p.mem⟩) i

end ThreeEdges.Boundary
