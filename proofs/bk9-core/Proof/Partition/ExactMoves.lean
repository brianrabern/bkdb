import Partition.Alternatives

/-! # A353 v2 VI §§3–4. Local moves have their exact target in a terminal class -/

namespace BK9.V3.Partition
open Finset Relation

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {i x y : V} {p q r s : Position V} {R : Finset V}

omit [Fintype V] in
theorem Extends.exact {F K A : Book V} {B H : Finset V} (reg : Extends G B H F K)
    (keep : Fixed G K A) (none : ∀ i, F i = Option.none → A i = Option.none) : F = K := by
  funext j
  cases h : F j with
  | some t =>
    obtain ⟨Q,z⟩ := t
    exact (reg.keep _ _ _ h).symm
  | none =>
    cases e : K j with
    | none => rfl
    | some t =>
      obtain ⟨Q,z⟩ := t
      obtain ⟨_,_,lab,_⟩ := keep _ _ _ e
      rw [none j h] at lab
      contradiction

theorem Local.move (a : Local G q r) (m : Reverse.Minimum G) (g : Stable G q) :
    Move G q r := by
  obtain ⟨s,step,left,right,reg⟩ := a.realize m g.toGood
  have keep := g.terminal.fixed m g.toReady (.single step)
  have l : r.left = s.left := by
    apply reg.2.2.2.1.exact keep.2.1
    cases a <;> simp [revise]
  have h : r.right = s.right := by
    apply reg.2.2.2.2.1.exact keep.2.2.2
    cases a <;> simp
  have marks := reg.2.2.1
  have same : r = s := by
    cases r; cases s
    simp only [Position.mk.injEq]
    exact ⟨left.symm,right.symm,l,h,marks⟩
  exact same.symm ▸ step

theorem Restricted.replace (a : Restricted G p q r) (step : Move G q s)
    (left : r.B = s.B) (right : r.H = s.H) : Restricted G p q s := by
  refine ⟨step,a.source,a.source.first,a.source.path.tail step,
    by rw [← left]; exact a.target.left,by rw [← right]; exact a.target.right,?_⟩
  intro t walk u v
  rw [displacement,displacement,← left,← right]
  exact a.target.max _ walk u v

theorem Ordinary.exact_release (a : Ordinary G q i x R) (m : Reverse.Minimum G)
    (c : Chosen G p q) (yr : y ∈ R) (o : OptionAt G p q y) :
    Restricted G p q {q with B := (insert x q.B).erase y,left := revise q.left x y} := by
  have g := c.stable m
  have ym : y ∈ insert x R := mem_insert_of_mem yr
  have act : Local G q {q with B := (insert x q.B).erase y,left := revise q.left x y} :=
    .release x y a.hole ((a.record g.toGood).sub yr) a.unique.no (a.unique.release ym)
      (g.primary.ordinary_exchange a.hole a.unique a.small ym).1
      (fun A sub five => (a.unique.only _ sub five).symm ▸ a.option_permission m c yr o)
  obtain ⟨r,step,left,right,_⟩ := a.option_release m c yr o
  exact step.replace (act.move m g) left right

theorem Ordinary.exact_fill (a : Ordinary G q i x R) (m : Reverse.Minimum G)
    (c : Chosen G p q) : Restricted G p q {q with H := insert x q.H} := by
  have ok := a.free_other m c
  obtain ⟨r,step,left,right⟩ := a.fill_other m c.toBest ok
  have move : Move G q.flip {q with H := insert x q.H}.flip :=
    (Local.fill x a.hole.flip ok).move m (c.stable m).flip
  exact step.replace (by simpa using move.flip) left right

end BK9.V3.Partition
