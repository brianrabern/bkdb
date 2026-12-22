import Reverse.Releases

/-! The exchange theorem for one six-clique. A marked clique has all moves
or at least two essential moves. An unmarked clique has at least three
essential removable members, including the present omission. -/
open Finset
namespace BK9.Reverse
open K6Free
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {J Q : Finset V} {X Y Z : Finset (Finset V)} {y r : V}

omit [DecidableRel G.Adj] in
theorem full_swap (s : MaxSplit G (J.erase y)) (hy : y ∈ J)
    (hy' : y ∈ removable G (J.erase y)ᶜ 3) :
    ∀ r ∈ removable G J 5, MaxSplit G (J.erase r) := by
  intro z hz
  have t := s.exchange hy' (z := z) (by rwa [insert_erase hy])
  rwa [insert_erase hy] at t

theorem Best.charge (g : Minimum G) (m : Best G (J.erase y) X)
    (h : y ∈ removable G (J.erase y)ᶜ 3)
    (d : degIn G J y = 6) : degIn G (J.erase y)ᶜ y = 3 := by
  have := (m.split.1.feasible h).degIn_add_le.trans (g.degree_le y)
  rw [degIn_erase_self,degIn_erase_self] at this
  have := m.split.1.degree g h
  omega

namespace Whole

omit [Fintype V] in
theorem missing_marks (a : Whole G J Q) (b : Inner G J X) (p : Marks G J Y)
    (hr : r ∈ essential G J Q X) :
    degIn G J r = 6 ∧ degIn G (cut Y) r = 0 := by
  obtain ⟨rq,t⟩ := mem_essential.mp hr
  have he := degIn_mono (G := G) (keep_anti (J \ Q) (p.le b.toPeak)) r
  have cap := a.cap rq
  have hsub := (a.at_full.mp p.nodes).sub
  have e := degIn_union (G := G) (disjoint_sdiff (s := cut Y) (t := J \ Q)) r
  rw [union_sdiff_of_subset hsub] at e
  have f := degIn_union (G := G) (disjoint_sdiff (s := Q) (t := J)) r
  rw [union_sdiff_of_subset a.sub] at f
  have := clique_deg a.six rq
  unfold keep at *
  omega

/-- Specialise A-089 to a unique six-clique. The two alternatives
distinguish a changing mark from a family of ordinary moves. -/
theorem moves (a : Whole G J Q) (m : Best G (J.erase y) Y) (g : Minimum G)
    (hy : y ∈ Q) (h : y ∈ removable G (J.erase y)ᶜ 3) :
    (∃ Z, Nodes G (J \ Q) Z ∧ Y = insert (Q.erase y) Z ∧
      ∃ E ⊆ Q, y ∈ E ∧ 2 ≤ E.card ∧ (E = Q ∨ ∀ v ∈ E, degIn G J v = 6) ∧
      ∀ v ∈ E, Best G (J.erase v) (insert (Q.erase v) Z)) ∨
    (Q.erase y ∉ Y ∧ ∃ E ⊆ Q, y ∈ E ∧ 3 ≤ E.card ∧
      ∀ v ∈ E, Best G (J.erase v) Y ∧ degIn G J v = 6 ∧ degIn G (cut Y) v = 0) := by
  obtain ⟨Z,o⟩ := marks_exists G (J \ Q)
  obtain ⟨X,b⟩ := inner_exists G J
  obtain ⟨W,p⟩ := marks_exists G J
  have swap := full_swap m.split (a.sub hy) h
  have hn := m.split.1.not_five g h
  rw [insert_erase (a.sub hy)] at hn
  have hrem := mem_removable.mpr ⟨a.sub hy,m.split.1.1⟩
  by_cases le : score G J X ≤ score G (J \ Q) Z + 34
  · left
    have hall := a.all_omit o b.toPeak (by omega)
    have alt : score G J X < score G (J \ Q) Z + 34 ∨ y ∈ essential G J Q X :=
      le.lt_or_eq.imp_right fun eq => a.force_tie o b hy eq m swap
    have he := m.marks.eq (a.drop o b hy le alt)
    have change : ∀ v ∈ Q, (score G J X < score G (J \ Q) Z + 34 ∨
        v ∈ essential G J Q X) → Best G (J.erase v) (insert (Q.erase v) Z) := by
      intro v hv hv'
      refine m.change (swap _ (hall hv)) (a.drop o b hv le hv') ?_ ?_
      · rw [he,a.deleteScore hv o.nodes,a.deleteScore hy o.nodes]
      · rw [he,deleted _ _ _ _ hv,deleted _ _ _ _ hy]
    refine ⟨Z,o.nodes,he,?_⟩
    rcases le.lt_or_eq with lt|eq
    · exact ⟨Q,Subset.rfl,hy,by rw [a.six.card_eq]; decide,Or.inl rfl,
        fun v hv => change v hv (.inl lt)⟩
    have := a.essential_count o.toPeak (a.at_full.mp b.nodes)
    exact ⟨essential G J Q X,filter_subset ..,alt.resolve_left (by omega),by omega,
      Or.inr (fun _ hv => (a.missing_marks b p hv).1),
      fun _ hv => change _ (mem_essential.mp hv).1 (.inr hv)⟩
  · right
    have gt := not_le.mp le
    have ey := a.force_heavy o b p gt hy hn hrem m swap
    have he := m.marks.eq (a.retain o b p gt ey)
    subst Y
    refine ⟨a.fresh hy (a.at_full.mp p.nodes),essential G J Q X ∩ removable G J 5,
      inter_subset_left.trans (filter_subset ..),mem_inter.mpr ⟨ey,hrem⟩,
      a.many o b.toPeak hn hrem gt,?_⟩
    intro v hv
    obtain ⟨ess,rem⟩ := mem_inter.mp hv
    have vq := (mem_essential.mp ess).1
    have n := a.retain o b p gt ess
    refine ⟨m.change (swap _ rem) n ?_ ?_,a.missing_marks b p ess⟩
    · have := a.essential_on_peak b ess p.toPeak
      have := a.essential_on_peak b ey p.toPeak
      omega
    · have e := n.nodes.size
      have f := m.marks.nodes.size
      rw [card_erase_of_mem (a.sub vq)] at e
      rw [card_erase_of_mem (a.sub hy)] at f
      omega

end Whole
end BK9.Reverse
