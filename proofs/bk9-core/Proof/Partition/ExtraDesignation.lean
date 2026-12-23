import Partition.MovingSite

/-! # A353 v2 VIII §5. At least five designations on a covered six -/

namespace BK9.V3.Partition
open Finset Relation

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {p q : Position V} {i x y v : V} {R : Finset V}

theorem extra_designation (h : i ∈ covered G p p.B) :
    ∃ u ∈ freeRows G p i, u ∉ p.B ∧ Designates G p i u := by
  obtain ⟨sel,t,tf,out⟩ := mem_covered.mp h
  have good : ∃ u ∈ freeRows G p i, u ∉ p.B ∧ u ∉ omission G p i := by
    by_cases bad : t ∈ omission G p i
    · obtain ⟨_,u,hu,diff,_⟩ := omission_spec bad
      exact ⟨u,(mem_sdiff.mp hu).1,(mem_sdiff.mp hu).2,
        fun h => diff (card_le_one.mp (omission_le G p i) _ bad _ h)⟩
    exact ⟨t,tf,out,bad⟩
  obtain ⟨u,uf,ub,ok⟩ := good
  exact ⟨u,uf,ub,sel.1,free_subset G p i uf,.inr (.inr ⟨sel,mem_sdiff.mpr ⟨uf,ok⟩⟩)⟩

theorem Stable.five_designations (g : Stable G p) (m : Reverse.Minimum G)
    (h : i ∈ covered G p p.B) : 5 ≤ (actual G p i ∩ assigned G p).card := by
  obtain ⟨u,_,out,du⟩ := extra_designation h
  obtain ⟨Q,z,lab⟩ := g.current_label m du.2.1
  have recd := g.left.label _ _ _ lab
  have sub : insert u Q ⊆ actual G p i ∩ assigned G p := by
    refine insert_subset (mem_inter.mpr ⟨du.2.1,mem_assigned.mpr ⟨_,du⟩⟩) ?_
    intro a ha
    have mem : a ∈ actual G p i := actual_in .refl lab ha
    exact mem_inter.mpr ⟨mem,mem_assigned.mpr ⟨i,du.1,mem,.inl (recd.sub ha)⟩⟩
  have size := card_le_card sub
  rw [card_insert_of_notMem (fun h => out (recd.sub h)),recd.four.card_eq] at size
  exact size

/-- A second F row on H keeps the index covered for every proposed release. -/
theorem Ordinary.keep_extra (a : Ordinary G q i x R) (m : Reverse.Minimum G)
    (b : Best G p q) (vf : v ∈ freeRows G p i) (out : v ∉ insert x q.B) (y : V) :
    covered G p q.B ⊆ covered G p ((insert x q.B).erase y) := by
  have mem := (a.reference m b).1
  intro j hj
  obtain ⟨sel,u,uf,off⟩ := mem_covered.mp hj
  apply mem_covered.mpr
  refine ⟨sel,?_⟩
  by_cases eq : i = j
  · subst j
    exact ⟨v,vf,fun h => out (mem_erase.mp h).2⟩
  have ne : u ≠ x := fun e => disjoint_left.mp (b.first.terminal.actual_apart m b.first.toReady eq)
    mem (e ▸ (mem_freeRows.mp uf).1)
  exact ⟨u,uf,fun h => off ((mem_insert.mp (mem_erase.mp h).2).resolve_left ne)⟩

end BK9.V3.Partition
