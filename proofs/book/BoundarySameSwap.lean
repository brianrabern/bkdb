import BoundaryArrivalCut

/-! # Two individually fatal changes by the same transposition work together -/
namespace ThreeEdges.Boundary
open Function Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest ThreeEdges.Fours ThreeEdges.Bits
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D S L P Q R : Finset V} {x y z : V}
local notation "Hh" => hi G S
local notation "Ll" => lo G S

variable {A B U T H : Finset V} {v : V} {w : V → ℤ}
    {c d f : V → ℕ} {a b : ℕ}

namespace ReturnTree
variable {C B : Finset (Finset V)}

open Projection ThreeEdges.Cut
variable {I J W : Finset V}

theorem same_swap (p : Piece G R P) (hc : ∀ x ∈ R, c x < 4)
    (sol : ListCol G P (palette G R c)) (i : x ∈ R)
    (ne : x ≠ y) (same : c x = c y) (k : a < 4)
    (bad : ¬ListCol G P (palette G R (update c x a)))
    (fail : ¬ListCol G P (palette G R (update c y a))) :
    ListCol G P (palette G R (together {x,y} c (fun _ => a))) := by
  let u := fun v => if v ∈ R then c v else 0
  let τ := Equiv.swap (c x) a
  have inv : Involutive τ := fun v => by simp [τ]
  have closed (b) (h : b ∈ range 4) : τ b ∈ range 4 := by
    by_cases n : b = c x
    · subst b; simpa [τ] using k
    by_cases l : b = a
    · subst b; simpa [τ] using hc _ i
    rwa [show τ b = b from Equiv.swap_apply_of_ne_of_ne n l]
  have col (v) : u v ∈ range 4 := by
    unfold u
    split
    · exact mem_range.mpr (hc _ ‹_›)
    decide
  let F := fun s => leftOver (range 4) (anchors G R) (shift τ u s)
  have eq (v) (m : c v = c x) :
      F (fun t => decide (t = v)) = palette G R (update c v a) := by
    funext w
    unfold F leftOver palette
    congr 1
    apply image_congr
    intro z n
    by_cases h : z = v
    · subst z; simp [shift,τ,u,(mem_anchors.mp n).1,m]
    simp [shift,h,u,(mem_anchors.mp n).1]
  have good : ListCol G P (leftOver (range 4) (anchors G R) u) := by
    have e : leftOver (range 4) (anchors G R) u = palette G R c := by
      funext w
      unfold leftOver palette
      congr 1
      exact image_congr fun _ n => ite_eq_left (mem_anchors.mp n).1
    rwa [e]
  have keep : ListCol G P (F (fun t => decide (t ∈ ({x,y} : Finset V)))) := by
    rcases protect (decompose p.conn p.ne) p.ne inv closed p.cap col good with h|⟨v,w,_,_,_,h⟩
    · exact h _
    have hit (z) (e : c z = c x) (b : ¬ListCol G P (palette G R (update c z a))) :
        v = z ∨ w = z := by
      by_contra! n
      apply b
      rw [← eq _ e]
      exact h _ (by simp [n.1,n.2])
    have r := hit x rfl bad
    have s := hit y same.symm fail
    apply h
    simp only [mem_insert,mem_singleton]
    grind
  have r : F (fun t => decide (t ∈ ({x,y} : Finset V))) =
      palette G R (together {x,y} c (fun _ => a)) := by
    funext w
    unfold F leftOver palette
    congr 1
    apply image_congr
    intro z n
    by_cases h : z ∈ ({x,y} : Finset V)
    · have e : c z = c x := by simp only [mem_insert,mem_singleton] at h; grind
      simp [shift,together,h,τ,u,(mem_anchors.mp n).1,e]
    simp [shift,together,h,u,(mem_anchors.mp n).1]
  rwa [← r]

end ReturnTree
end ThreeEdges.Boundary
