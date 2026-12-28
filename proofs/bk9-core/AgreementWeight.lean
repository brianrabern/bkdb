import AgreementGate

/-! Conservation on the boundary of a connected piece. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest
open Reopen.Door.Clear.Tri.Signed
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {R T D : Finset V} {x y : V} {c d : V → ℕ} {w : V → ℤ}

def load (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) (w : V → ℤ) (v : V) :=
  ∑ i ∈ D, if G.Adj i v then w i else 0

namespace Piece
variable (p : Piece G R T D)
include p

omit [Fintype V] in
theorem balance (b : Balanced G w D) (bad : ¬ ListCol G D (residual G R T c))
    {k} (bound : k < 4) :
    (∑ v ∈ R \ T, if c v = k then load G D w v else 0) = ∑ i ∈ D, w i := by
  have localEq (i) (m : i ∈ D) :
      (∑ v ∈ R \ T, if c v = k then (if G.Adj i v then w i else 0) else 0) =
      w i - contribution (residual G R T c) w k i := by
    by_cases f : k ∈ (anchors G (R \ T) i).image c
    · have no : k ∉ residual G R T c i := fun r => (mem_sdiff.mp r).2 f
      obtain ⟨v,n,a⟩ := mem_image.mp f
      obtain ⟨u,e⟩ := mem_anchors.mp n
      rw [sum_eq_single_of_mem v u]
      · simp [a,e,contribution,no]
      intro j l ne
      split_ifs with r g
      · exact (ne (p.inj bad m (mem_anchors.mpr ⟨l,g⟩) n (r.trans a.symm))).elim
      · rfl
      rfl
    have yes : k ∈ residual G R T c i := mem_sdiff.mpr ⟨mem_range.mpr bound,f⟩
    simp only [contribution,ite_eq_left yes,sub_self]
    apply sum_eq_zero
    intro j l
    split_ifs with r g
    · exact (f (mem_image.mpr ⟨j,mem_anchors.mpr ⟨l,g⟩,r⟩)).elim
    · rfl
    rfl
  have t := sum_congr rfl localEq
  rw [sum_comm,sum_sub_distrib,conservation b (fun _ m => p.room c m) bad k,sub_zero] at t
  rw [← t]
  apply sum_congr rfl
  intro i _
  by_cases e : c i = k <;> simp [e,load]

omit [Fintype V] in
theorem compare (b : Balanced G w D) (mx : x ∈ R \ T) (my : y ∈ R \ T) (ne : x ≠ y)
    (same : ∀ i ∈ Common.off R T x y, c i = d i)
    (bc : ¬ ListCol G D (residual G R T c)) (bd : ¬ ListCol G D (residual G R T d))
    {k} (bound : k < 4) :
    (if c x = k then load G D w x else 0) + (if c y = k then load G D w y else 0) =
    (if d x = k then load G D w x else 0) + (if d y = k then load G D w y else 0) := by
  let W := Common.off R T x y
  have cut (f : V → ℕ) (bad : ¬ ListCol G D (residual G R T f)) := p.balance b bad bound
  have sub : ({x,y} : Finset V) ⊆ R \ T := insert_subset mx (singleton_subset_iff.mpr my)
  have eq := (cut c bc).trans (cut d bd).symm
  have part : R \ T = {x,y} ∪ W := (union_sdiff_of_subset sub).symm
  have dis : Disjoint ({x,y} : Finset V) W := disjoint_sdiff
  have rest : (∑ i ∈ W, if c i = k then load G D w i else 0) =
      ∑ i ∈ W, if d i = k then load G D w i else 0 :=
    sum_congr rfl fun i m => by rw [same i m]
  rw [part,sum_union dis,sum_union dis,rest] at eq
  simpa only [sum_insert (show x ∉ ({y} : Finset V) by simp [ne]),sum_singleton]
    using add_right_cancel eq
end Piece
end BK9.V3.Agreement
