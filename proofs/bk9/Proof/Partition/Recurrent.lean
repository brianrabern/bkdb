import Partition.NoTransfer

/-! # A353 v2 V §4. Fixed labels and ambient supports on any return walk -/

namespace BK9.V3.Partition
open Finset Relation

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {F L : Book V} {i : V} {p q r : Position V}

theorem walk_ready (m : Reverse.Minimum G) (walk : ReflTransGen (Move G) p q)
    (h : Ready G p) : Ready G q := by
  induction walk with
  | refl => exact h
  | tail _ step ih => exact step.ready m ih

theorem walk_flip (walk : ReflTransGen (Move G) p q) : ReflTransGen (Move G) p.flip q.flip := by
  induction walk with
  | refl => exact .refl
  | tail _ step ih => exact ih.tail step.flip

theorem walk_carries (m : Reverse.Minimum G) (h : Ready G p)
    (walk : ReflTransGen (Move G) p q) (back : ReflTransGen (Move G) q p)
    (i : V) : Carries G p.left q.left i := by
  induction walk using ReflTransGen.head_induction_on with
  | refl => exact .same _ _ _
  | head step rest ih =>
    exact (reversible_carries m h step (rest.trans back) i).trans
      (ih (step.ready m h) (back.tail step))

def Fixed (G : SimpleGraph V) (F L : Book V) : Prop :=
  ∀ i Q z, F i = some (Q,z) → ∃ R w, L i = some (R,w) ∧ support G R = support G Q

theorem fixed_of_return (m : Reverse.Minimum G) (h : Ready G p)
    (walk : ReflTransGen (Move G) p q) (back : ReflTransGen (Move G) q p) :
    Fixed G p.left q.left := by
  intro i Q z old
  obtain ⟨R,w,mem,sub⟩ := walk_carries m h walk back i _ _ old
  obtain ⟨U,y,ret,sub'⟩ := walk_carries m (walk_ready m walk h) back walk i _ _ mem
  rw [old] at ret
  cases ret
  exact ⟨R,w,mem,Set.Subset.antisymm sub sub'⟩

omit [Fintype V] in
theorem Local.marks (step : Local G p q) : p.marks = q.marks := by cases step <;> rfl

omit [Fintype V] in
theorem Position.marks_flip (p : Position V) (x : V × V) :
    x ∈ p.flip.marks ↔ x.swap ∈ p.marks := by
  rw [Position.flip,mem_image]
  constructor
  · rintro ⟨y,hy,rfl⟩
    simpa
  exact fun h => ⟨x.swap,h,by simp⟩

theorem OptionalMove.marks (step : OptionalMove G p q) : p.marks ⊆ q.marks := by
  rcases step with ex | extra | shrink
  · cases ex with
    | mark => exact subset_insert _ _
    | _ => exact Subset.refl _
  · cases extra <;> exact Subset.refl _
  cases shrink <;> exact Subset.refl _

theorem Move.marks (step : Move G p q) : p.marks ⊆ q.marks := by
  rcases step with ⟨r,act,_,_,same,_⟩ | left | right
  · rw [← same]
    rcases act with f | f
    · exact f.marks.le
    intro x hx
    have m := (p.marks_flip x.swap).mpr (by simpa)
    rw [f.marks] at m
    simpa using (r.marks_flip x.swap).mp m
  · exact left.marks
  intro x hx
  have m := right.marks ((p.marks_flip x.swap).mpr (by simpa))
  simpa using (q.marks_flip x.swap).mp m

theorem Terminal.marks (t : Terminal (Move G) r)
    (walk : ReflTransGen (Move G) r p) : r.marks = p.marks :=
  t.constant Position.marks (fun _ _ _ a => a.marks) walk

theorem Terminal.fixed (t : Terminal (Move G) r) (m : Reverse.Minimum G) (h : Ready G r)
    (walk : ReflTransGen (Move G) r p) :
    Fixed G r.left p.left ∧ Fixed G p.left r.left ∧
    Fixed G r.right p.right ∧ Fixed G p.right r.right := by
  have g := walk_ready m walk h
  have ret := t p walk
  exact ⟨fixed_of_return m h walk ret,fixed_of_return m g ret walk,
    fixed_of_return m h.flip (walk_flip walk) (walk_flip ret),
    fixed_of_return m g.flip (walk_flip ret) (walk_flip walk)⟩

end BK9.V3.Partition
