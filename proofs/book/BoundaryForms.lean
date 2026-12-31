import BoundaryScore

/-! # Recover the contribution of a side at a cut vertex -/
namespace ThreeEdges.Boundary
open Function Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest ThreeEdges.Fours ThreeEdges.Bits
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D S L P Q R : Finset V} {x y z : V}
local notation "Hh" => hi G S
local notation "Ll" => lo G S

variable {A B U T H : Finset V} {v : V} {w : V → ℤ}
    {c d f : V → ℕ} {a b : ℕ}

namespace Score
variable {I : Type} {g : I → V → ℕ} {M : I → V → Finset ℕ} {F : V → Form V}

structure Chart (G : SimpleGraph V) [DecidableRel G.Adj] (U R : Finset V)
    (g : I → V → ℕ) (M : I → V → Finset ℕ) (F : V → Form V) : Prop where
  bad : ∀ i, Bad G U (M i)
  rep : ∀ i, ∀ v ∈ U, ∀ a < 4, read R (F v) (g i) a = if a ∈ M i v then 1 else 0

noncomputable def restriction (A : Finset V) (v : V) (w : V → ℤ) (F : V → Form V) :=
  update F v (0 - ∑ y ∈ A.erase v, w y • F y)

noncomputable def halves (G : SimpleGraph V) (A : Finset V) (v : V) (M : I → V → Finset ℕ) :=
  fun i => restrictAt G A (M i) v

theorem Chart.side (t : Chart G U R g M F) (p : SplitAt G U A B v) (cn : ConnOn G U)
    (bal : Balanced G w A) (one : w v = 1) :
    Chart G A R g (halves G A v M) (restriction A v w F) := by
  refine ⟨fun i => (t.bad i).side p cn,?_⟩
  intro i x j a k
  by_cases n : x = v
  · subst x
    rw [restriction,update_self,subtract,blend]
    have h := cancel_list bal ((t.bad i).side p cn) a
    rw [side_sum v p a w] at h
    have eq : (∑ y ∈ A.erase v, w y * read R (F y) (g i) a) =
        ∑ y ∈ A.erase v, mark w (M i) a y := by
      apply sum_congr rfl
      intro y l
      rw [t.rep _ _ (p.sub (mem_erase.mp l).2) _ k]
      simp [mark]
    rw [eq,show read R 0 (g i) a = 0 from by simp [read]]
    unfold halves
    unfold mark at h
    rw [one] at h
    unfold mark
    omega
  simpa only [restriction,halves,restrictAt,update_of_ne n] using t.rep i x (p.sub j) a k

theorem Chart.part (t : Chart G U R g M F) (p : SplitAt G U A B v) (cn : ConnOn G U)
    (w z : V → ℤ) (l : Balanced G w A) (r : Balanced G z B) (u : w v = 1) (s : z v = 1)
    (inh : Inherits R g c) (k : a < 4) :
    read R (F v) c a = read R (restriction A v w F v) c a +
      read R (restriction B v z F v) c a := by
  have h : read R (F v - restriction A v w F v) c a = read R (restriction B v z F v) c a := by
    apply inh.equal k
    intro i
    rw [subtract,t.rep _ _ (p.sub p.mem) _ k,(t.side p cn l u).rep i v p.mem a k,
      (t.side p.rev cn r s).rep i v p.rev.mem a k]
    unfold halves
    have e := split_one p cn (t.bad i) a
    have d := split_one p.rev cn (t.bad i) a
    split_ifs <;> first | rfl | omega | tauto
  rw [subtract] at h
  omega

end Score
end ThreeEdges.Boundary
