import Partition.ThreeOptions

/-! # A353 v2 VI §3. Each participating support supplies an original option -/

namespace BK9.V3.Partition
open Finset

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {i x y : V} {p q : Position V} {Q L : Finset V}

structure Obstruction (G : SimpleGraph V) [DecidableRel G.Adj] (p q : Position V)
    (L Q : Finset V) : Prop where
  chosen : Chosen G p q
  five : G.IsNClique 5 Q
  sub : Q ⊆ L
  away : Disjoint Q q.B
  options : ∀ x ∈ omissions G L Q, OptionAt G p q x

namespace Obstruction

theorem at_most_two (o : Obstruction G p q L Q) (m : Reverse.Minimum G) (i : V) :
    (Q ∩ actual G p i).card ≤ 2 := by
  have h := o.chosen.first.toStable
  have inc : Q ∩ actual G p i ⊆ actual G p i \ q.B := fun _ hv =>
    mem_sdiff.mpr ⟨(mem_inter.mp hv).2,disjoint_left.mp o.away (mem_inter.mp hv).1⟩
  have upper := (o.chosen.stable m).off_bound m i
  rw [← h.actual_eq o.chosen.path] at upper
  exact (card_le_card inc).trans upper

theorem not_special (o : Obstruction G p q L Q) (m : Reverse.Minimum G)
    (xq : x ∈ Q) (i : V) : ¬ Special G p i x := by
  intro sp
  obtain ⟨⟨_,a,mem⟩,_⟩ := sp.data m o.chosen.first.toStable
  have lo := a.intersection m mem o.five xq
  have hi := o.at_most_two m i
  omega

theorem partner (o : Obstruction G p q L Q) (m : Reverse.Minimum G)
    (mem : x ∈ omissions G L Q) (free : x ∈ freeRows G p i) :
    ∃ y ∈ omissions G L Q, x ≠ y ∧ Q ∩ actual G p i = {x,y} := by
  have h := o.chosen.first.toStable
  obtain ⟨xk,size,_,many⟩ := mem_freeRows.mp free
  have xq := (mem_omissions.mp mem).1
  have two := le_antisymm (o.at_most_two m i) (many _ o.five xq)
  have hit := mem_inter.mpr (show x ∈ Q ∧ x ∈ actual G p i from ⟨xq,xk⟩)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < ((Q ∩ actual G p i).erase x).card by
    rw [card_erase_of_mem hit,two]; decide)
  obtain ⟨ne,yin⟩ := mem_erase.mp hy
  have six : G.IsNClique 6 (actual G p i) :=
    ⟨h.terminal.actual_clique m h.toReady i,size⟩
  have twins := shared_twins m o.five six two hit yin ne.symm
  have key := eq_of_subset_of_card_le (insert_subset hit (singleton_subset_iff.mpr yin))
    (by rw [two,card_pair ne.symm])
  exact ⟨y,twins.omit o.sub o.five mem (mem_inter.mp yin).1,ne.symm,key.symm⟩

theorem original (o : Obstruction G p q L Q) (m : Reverse.Minimum G)
    (mem : x ∈ omissions G L Q) (own : x ∈ actual G p i) :
    ∃ y ∈ omissions G L Q, y ∈ actual G p i ∧ y ∈ p.B := by
  by_cases orig : x ∈ p.B
  · exact ⟨x,mem,own,orig⟩
  have h := o.chosen.first.toStable
  have d := h.assigned_index m own ((o.options _ mem).data m o.chosen).1
  obtain ⟨xf,xnot⟩ := d.extra m h orig
  obtain ⟨y,hit,ne,eq⟩ := o.partner m mem xf
  have hy : y ∈ actual G p i := (mem_inter.mp (show y ∈ Q ∩ actual G p i by rw [eq]; simp)).2
  refine ⟨y,hit,hy,?_⟩
  by_contra off
  have other := h.assigned_index m hy ((o.options _ hit).data m o.chosen).1
  obtain ⟨yf,ynot⟩ := other.extra m h off
  exact (h.omit_pair m (mem_sdiff.mpr ⟨xf,orig⟩) (mem_sdiff.mpr ⟨yf,off⟩)
    ne o.five eq).elim xnot ynot

end Obstruction
end BK9.V3.Partition
