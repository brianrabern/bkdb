import Partition.Carry

/-! # A353 v2 V §4. The only possible interrupted label trace is a transfer -/

namespace BK9.V3.Partition
open Finset

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {i : V} {p q : Position V}

def Erased (G : SimpleGraph V) [DecidableRel G.Adj] (p q : Position V) (i : V) : Prop :=
  ∃ x w s R j K, Protected G p i x R ∧ Double G R (anchors G p.H x) x w s ∧ s ∈ R ∧
    Install p.right (anchors G p.H x) x j K ∧ q = p.transfer i K

theorem Exchange.trace (a : Exchange G p q) (m : Reverse.Minimum G) (h : Good G p) (i : V) :
    (Carries G p.left q.left i ∨ Erased G p q i) ∧ Carries G p.right q.right i := by
  cases a with
  | @transfer k x w s R j K c d sr reg =>
    refine ⟨?_,.of_keep (fun _ _ mem => reg.keep mem)⟩
    by_cases eq : i = k
    · subst k
      exact .inr ⟨x,w,s,R,j,K,c,d,sr,reg,rfl⟩
    left
    change Carries G p.left (Function.update p.left k none) i
    exact .of_keep fun Q z mem => (Function.update_of_ne eq _ _).trans mem
  | mark _ _ _ reg => exact ⟨.inl (.same _ _ _),.of_keep (fun _ _ mem => reg.keep mem)⟩
  | single c only _ _ _ => exact (c.carries m h only.1 i).imp_left Or.inl
  | double c d _ => exact (c.carries m h d.xp i).imp_left Or.inl

theorem Extra.carries (a : Extra G p q) (i : V) :
    Carries G p.left q.left i ∧ Carries G p.right q.right i := by
  cases a with
  | compare => exact ⟨.same _ _ _, .same _ _ _⟩
  | exit _ _ _ _ _ _ reg | three _ _ _ _ _ reg =>
    exact ⟨.of_keep (fun _ _ h => reg.keep h),.same _ _ _⟩

theorem Shrink.carries (a : Shrink G p q) (m : Reverse.Minimum G) (i : V) :
    Carries G p.left q.left i ∧ Carries G p.right q.right i := by
  cases a with
  | register _ reg => exact ⟨.same _ _ _,.of_keep (fun _ _ h => reg.keep h)⟩
  | @change x a b j u z c old _ _ hu _ =>
    refine ⟨.same _ _ _,?_⟩
    intro Q t mem
    by_cases eq : i = j
    · subst j
      rw [old] at mem
      cases mem
      exact ⟨_,x,Function.update_self ..,(c.tips.strict m hu).1⟩
    exact ⟨Q,t,(Function.update_of_ne eq _ _).trans mem,Set.Subset.rfl⟩

theorem OptionalMove.trace (a : OptionalMove G p q) (m : Reverse.Minimum G) (h : Good G p)
    (i : V) :
    (Carries G p.left q.left i ∨ Erased G p q i) ∧ Carries G p.right q.right i := by
  rcases a with ex | other | shrink
  · exact ex.trace m h i
  · exact (other.carries i).imp_left Or.inl
  exact (shrink.carries m i).imp_left Or.inl

theorem Move.trace (a : Move G p q) (m : Reverse.Minimum G) (h : Good G p) (i : V) :
    Carries G p.left q.left i ∨ Erased G p q i := by
  rcases a with old | left | right
  · exact .inl (old.carries m h i).1
  · exact (left.trace m h i).1
  exact .inl (right.trace m h.flip i).2

omit [Fintype V] in
theorem Register.flip (a : Register G p q) : Register G p.flip q.flip :=
  ⟨a.2.1,a.1,congrArg (Finset.image Prod.swap) a.2.2.1,
    a.2.2.2.2.1,a.2.2.2.1,a.2.2.2.2.2.2,a.2.2.2.2.2.1⟩

theorem Move.flip (a : Move G p q) : Move G p.flip q.flip := by
  rcases a with ⟨r,step,reg⟩ | left | right
  · refine .inl ⟨r.flip,?_,reg.flip⟩
    simpa using step.symm
  · exact .inr (.inr (by simpa using left))
  exact .inr (.inl right)

end BK9.V3.Partition
