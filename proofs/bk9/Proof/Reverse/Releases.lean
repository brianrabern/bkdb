import Reverse.Essential

/-! The three cases B<A, B=A, B>A for the unique six-clique. -/
open Finset
namespace BK9.Reverse
open K6Free
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q P J D : Finset V} {X Y Z W : Finset (Finset V)} {r y : V}

theorem Marks.eq (m : Marks G J X) (n : Marks G J Y) : X = Y :=
  Subset.antisymm (m.le n.toPeak) (n.le m.toPeak)

namespace Whole

theorem drop (a : Whole G J Q) (o : Marks G (J \ Q) Z) (b : Inner G J X)
    (hr : r ∈ Q) (le : score G J X ≤ score G (J \ Q) Z + 34)
    (ok : score G J X < score G (J \ Q) Z + 34 ∨ r ∈ essential G J Q X) :
    Marks G (J.erase r) (insert (Q.erase r) Z) := by
  have low : ∀ W, Nodes G (J \ Q) W →
      score G (J.erase r) W < score G (J \ Q) Z + 24 := by
    intro T h
    rcases ok with lt|e
    · have := b.best _ (a.at_full.mpr h)
      have := a.retainScore hr h
      omega
    · have := a.essential_upper b e h
      omega
  have eq := a.deleteScore hr o.nodes
  have p : Peak G (J.erase r) (insert (Q.erase r) Z) := by
    refine ⟨a.add hr o.nodes,fun W n => ?_⟩
    rcases a.cases_nodes hr n with w|⟨T,t,rfl⟩
    · have := low _ w; omega
    rw [a.deleteScore hr t,eq]
    exact Nat.add_le_add_right (o.best _ t) _
  refine ⟨p,fun W w => ?_⟩
  have := w.eq p
  rcases a.cases_nodes hr w.nodes with h|⟨T,t,rfl⟩
  · have := low _ h; omega
  have et := a.deleteScore hr t
  have tp : Peak G (J \ Q) T := ⟨t,fun R n => by have := o.best R n; omega⟩
  rw [card_insert_of_notMem (a.fresh hr o.nodes),card_insert_of_notMem (a.fresh hr t)]
  exact Nat.succ_le_succ (o.few T tp)

/-- At the equal scores, a nonessential omission admits a retained
maximiser. Hence its largest optimum cannot delete the five-clique. -/
theorem retain_tie (a : Whole G J Q) (o : Marks G (J \ Q) Z) (b : Inner G J X)
    (hr : r ∈ Q) (eq : score G J X = score G (J \ Q) Z + 34)
    (hn : r ∉ essential G J Q X) :
    Peak G (J.erase r) X ∧ Peak G (J.erase r) (insert (Q.erase r) Z) := by
  have nx := a.at_full.mp b.nodes
  have h : degIn G (keep (J \ Q) X) r = 0 := by
    by_contra! ne
    exact hn (mem_essential.mpr ⟨hr, Nat.pos_of_ne_zero ne⟩)
  have e := a.retainScore hr nx
  rw [h] at e
  have k := a.deleteScore hr o.nodes
  have p : Peak G (J.erase r) X := by
    refine ⟨a.extend hr nx,fun W w => ?_⟩
    rcases a.cases_nodes hr w with n|⟨T,t,rfl⟩
    · have := b.best _ (a.at_full.mpr n)
      have := a.retainScore hr n
      omega
    rw [a.deleteScore hr t]
    have := o.best _ t
    omega
  exact ⟨p,a.add hr o.nodes,fun T t => by have := p.best _ t; omega⟩

theorem keep_lt (a : Whole G J Q) (o : Marks G (J \ Q) Z) (b : Inner G J X)
    (hr : r ∈ Q) (eq : score G J X = score G (J \ Q) Z + 34)
    (hn : r ∉ essential G J Q X) (m : Marks G (J.erase r) Y) :
    (keep (J \ Q) Z).card < (keep (J.erase r) Y).card ∧
    score G (J.erase r) Y = score G (J \ Q) Z + 24 := by
  obtain ⟨p,q⟩ := a.retain_tie o b hr eq hn
  refine ⟨?_,(m.toPeak.eq q).trans (a.deleteScore hr o.nodes)⟩
  have lt := card_lt_card (ssubset_of_subset_of_ne (m.le q) (by
    intro e
    have hm : Q.erase r ∈ Y := by rw [e]; exact mem_insert_self ..
    exact a.fresh hr (a.at_full.mp b.nodes) (m.le p hm)))
  rw [← deleted J Q r Z hr]
  have := q.nodes.size
  have := m.nodes.size
  omega

variable [Fintype V]

/-- The omitted member must be essential at a tie. -/
theorem force_tie (a : Whole G J Q) (o : Marks G (J \ Q) Z) (b : Inner G J X)
    (hy : y ∈ Q) (eq : score G J X = score G (J \ Q) Z + 34)
    (m : Best G (J.erase y) Y) (swap : ∀ r ∈ removable G J 5, MaxSplit G (J.erase r)) :
    y ∈ essential G J Q X := by
  by_contra h
  obtain ⟨lt,e⟩ := a.keep_lt o b hy eq h m.marks
  have c := a.essential_count o.toPeak (a.at_full.mp b.nodes)
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (essential G J Q X).card by omega)
  have rq := (mem_essential.mp hr).1
  have sp := swap r (a.all_omit o b.toPeak (by omega) rq)
  have cnt := m.minKeep _ _ sp (a.drop o b rq eq.le (.inr hr))
    ((a.deleteScore rq o.nodes).trans e.symm)
  rw [deleted _ _ _ _ rq] at cnt
  exact lt.not_ge cnt

/-- When B>A, a nonessential omission would lose a unit in the first priority. -/
theorem force_heavy (a : Whole G J Q) (o : Marks G (J \ Q) Z) (b : Inner G J X)
    (p : Marks G J W) (gt : score G (J \ Q) Z + 34 < score G J X)
    (hy : y ∈ Q) (hn : ¬ ColOn G J 5) (hrem : y ∈ removable G J 5)
    (m : Best G (J.erase y) Y) (swap : ∀ r ∈ removable G J 5, MaxSplit G (J.erase r)) :
    y ∈ essential G J Q X := by
  by_contra h
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (essential G J Q X ∩ removable G J 5).card by
    have := a.many o b.toPeak hn hrem gt; omega)
  obtain ⟨re,rr⟩ := mem_inter.mp hr
  have e := a.essential_on_peak b re p.toPeak
  have := m.minScore _ _ (swap _ rr) (a.retain o b p gt re)
  have nx := a.at_full.mp b.nodes
  have := m.marks.best _ (a.extend hy nx)
  have t := a.retainScore hy nx
  have u : degIn G (keep (J \ Q) X) y = 0 := by
    by_contra! ne
    exact h (mem_essential.mpr ⟨hy,Nat.pos_of_ne_zero ne⟩)
  omega
end Whole

theorem Best.change [Fintype V] (m : Best G D X) (sp : MaxSplit G J) (n : Marks G J Y)
    (eq : score G J Y = score G D X) (sz : (keep J Y).card = (keep D X).card) :
    Best G J Y := by
  refine ⟨sp,n,fun F Z a b => eq.le.trans (m.minScore F Z a b),fun F Z a b e => ?_⟩
  exact sz.le.trans (m.minKeep F Z a b (e.trans eq))

end BK9.Reverse
