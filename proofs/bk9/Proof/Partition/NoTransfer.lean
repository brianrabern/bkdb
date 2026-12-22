import Partition.ForbidSwap

/-! # A353 v2 V §4. A transfer cannot lie on a return walk -/

namespace BK9.V3.Partition
open Finset Relation

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {A K : Finset V} {i j : V} {p q r : Position V}

theorem Move.backward (step : Move G p q) (m : Reverse.Minimum G) (h : Ready G p)
    (a : Triangle G A K) (k : SixAt G p.right j K)
    (present : Occurs q.left A K) : Occurs p.left A K := by
  have after : SixAt G q.right j K := SixAt.next (p := p.flip) k m h.toGood.flip step.flip
  have g := step.ready m h
  rcases step with old | (ex | other | shrink) | (ex | other | shrink)
  · exact old.backward m h.toGood g.toGood a after present
  · exact ex.backward_left m h.toGood g.toGood a k after present
  · exact other.backward m h.toGood a k present
  · rw [shrink.first_book] at present
    exact present
  · exact ex.backward_right m h.toGood g.toGood a k after present
  · have eq : q.left = p.left := other.other_book
    rwa [eq] at present
  exact shrink.backward m a present

theorem no_reappearance (m : Reverse.Minimum G) (walk : ReflTransGen (Move G) p q)
    (h : Ready G p) (a : Triangle G A K) (k : SixAt G p.right j K)
    (clear : ¬ Occurs p.left A K) : ¬ Occurs q.left A K := by
  induction walk using ReflTransGen.head_induction_on with
  | refl => exact clear
  | head step _ ih =>
    exact ih (step.ready m h) (SixAt.next (p := Position.flip _) k m h.toGood.flip step.flip)
      (fun present => clear (step.backward m h a k present))

/-- After a transfer its index is empty, and every other candidate for
one of the forbidden labels would already have overlapped the erased one. -/
theorem Erased.barrier (e : Erased G p q i) (m : Reverse.Minimum G) (h : Good G p) :
    ∃ A K j, Triangle G A K ∧ SixAt G q.right j K ∧ Occurs p.left A K ∧
      ¬ Occurs q.left A K := by
  obtain ⟨x,w,s,R,j,L,c,d,sr,reg,rfl⟩ := e
  obtain ⟨z,old⟩ := c.labelled
  obtain ⟨u,lab⟩ := reg.label
  have a := d.triangle m sr
  have original : (insert w R).erase w = R := erase_insert d.wr.outside
  refine ⟨_,_,j,a,⟨a.six,_,u,lab,(d.supports m).2⟩,
    ⟨i,w,z,by simp [d.wp],by rw [original]; exact old⟩,?_⟩
  rintro ⟨l,t,v,ht,mem⟩
  change Function.update p.left i none l = _ at mem
  by_cases same : l = i
  · simp [same] at mem
  rw [Function.update_of_ne same] at mem
  have sep := h.left.apart _ _ _ _ _ _ old mem (Ne.symm same)
  have inc : R ⊆ {t} := by
    intro y yr
    by_contra out
    have yt : y ≠ t := fun e => out (mem_singleton.mpr e)
    exact disjoint_left.mp sep yr (mem_erase.mpr ⟨yt,mem_insert_of_mem yr⟩)
  have le := card_le_card inc
  rw [d.left.card_eq,card_singleton] at le
  omega

theorem Erased.no_return (e : Erased G p q i) (m : Reverse.Minimum G) (h : Ready G p) :
    ¬ ReflTransGen (Move G) q p := by
  obtain ⟨A,K,j,a,k,occ,clear⟩ := e.barrier m h.toGood
  have step : Move G p q := by
    obtain ⟨_,_,_,_,_,_,c,d,sr,reg,rfl⟩ := e
    exact .inr (.inl (.inl (.transfer c d sr reg)))
  exact fun path => no_reappearance m path (step.ready m h) a k clear occ

theorem reversible_carries (m : Reverse.Minimum G) (h : Ready G p) (step : Move G p q)
    (back : ReflTransGen (Move G) q p) (i : V) : Carries G p.left q.left i :=
  (step.trace m h.toGood i).resolve_right (fun e => e.no_return m h back)

end BK9.V3.Partition
