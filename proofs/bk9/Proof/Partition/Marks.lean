import Partition.Locked

/-! # A353 v2 V §4. Every mark permanently denotes two mutually completed labels -/

namespace BK9.V3.Partition
open Finset Relation

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {R K : Finset V} {i j x w : V} {p q r : Position V} {F : Book V}

def Sealed (G : SimpleGraph V) (p : Position V) (i j : V) : Prop :=
  ∃ A K, Locked G p i j A K ∧ A.card = 5 ∧ K.card = 5

def Marked (G : SimpleGraph V) (p : Position V) : Prop :=
  ∀ i j, (i,j) ∈ p.marks → Sealed G p i j

omit [Fintype V] [DecidableRel G.Adj] in
theorem Sealed.flip (l : Sealed G p i j) : Sealed G p.flip j i := by
  obtain ⟨A,K,b,a,c⟩ := l
  exact ⟨K,A,b.flip,c,a⟩

theorem Sealed.next (l : Sealed G p i j) (m : Reverse.Minimum G)
    (h : Good G p) (step : Move G p q) : Sealed G q i j := by
  obtain ⟨A,K,b,a,c⟩ := l
  exact ⟨A,K,b.next m h a c step,a,c⟩

theorem Protected.sealed (c : Protected G p i x R) (m : Reverse.Minimum G)
    (h : Good G p) (only : Sole G R w) (one : Sole G (anchors G p.H x) x)
    (reg : Install p.right (anchors G p.H x) x j F) : Sealed G (p.pair i j F) i j := by
  obtain ⟨z,mem⟩ := c.labelled
  obtain ⟨u,lab⟩ := reg.label
  have both := c.paired m h only.1
  have left := both.left.insert both.wr
  have right := both.right.insert both.xp
  refine ⟨_,_,⟨left.isClique,right.isClique,?_,⟨R,z,mem,only.support_eq⟩,
    ⟨_,u,lab,one.support_eq⟩⟩,left.card_eq,right.card_eq⟩
  have eq : insert w R ∪ insert x (anchors G p.H x) = R ∪ anchors G p.H x := by
    apply Subset.antisymm
    · exact union_subset (insert_subset (mem_union_right _ both.wp) subset_union_left)
        (insert_subset (mem_union_left _ both.xr) subset_union_right)
    exact union_subset_union (subset_insert _ _) (subset_insert _ _)
  rw [eq,card_union_of_disjoint both.sep,both.left.card_eq,both.right.card_eq]

theorem OptionalMove.fresh_mark (a : OptionalMove G p q) (m : Reverse.Minimum G)
    (h : Good G p) (old : (i,j) ∉ p.marks) (mem : (i,j) ∈ q.marks) :
    Sealed G q i j := by
  rcases a with ex | extra | shrink
  · cases ex with
    | @mark k x w R l F c only one reg =>
      have eq : (i,j) = (k,l) := (mem_insert.mp mem).resolve_right old
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact c.sealed m h only one reg
    | _ => exact (old mem).elim
  · cases extra <;> exact (old mem).elim
  cases shrink <;> exact (old mem).elim

theorem Move.marked (step : Move G p q) (m : Reverse.Minimum G)
    (h : Good G p) (old : Marked G p) : Marked G q := by
  intro i j mem
  by_cases prior : (i,j) ∈ p.marks
  · exact (old i j prior).next m h step
  rcases step with ⟨r,act,_,_,same,_⟩ | left | right
  · rw [← same] at mem
    rcases act with localStep | other
    · rw [← localStep.marks] at mem
      exact (prior mem).elim
    have hit := (r.marks_flip (j,i)).mpr mem
    rw [← other.marks] at hit
    exact (prior ((p.marks_flip _).mp hit)).elim
  · exact left.fresh_mark m h prior mem
  have f := right.fresh_mark m h.flip (i := j) (j := i)
    (fun hit => prior ((p.marks_flip _).mp hit)) ((q.marks_flip _).mpr mem)
  simpa using f.flip

theorem walk_marked (m : Reverse.Minimum G) (walk : ReflTransGen (Move G) p q)
    (h : Ready G p) (old : Marked G p) : Marked G q := by
  induction walk with
  | refl => exact old
  | tail pre step ih => exact step.marked m (walk_ready m pre h).toGood ih

end BK9.V3.Partition
