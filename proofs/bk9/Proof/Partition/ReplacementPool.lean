import Partition.ReleasedOption

/-! # A353 v2 VI §3. Enough designated occupants preserve coverage -/

namespace BK9.V3.Partition
open Finset Relation

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {i x y : V} {p q : Position V} {R : Finset V}

def Pool (G : SimpleGraph V) [DecidableRel G.Adj] (p q : Position V) (i x : V)
    (R D : Finset V) : Prop :=
  D ⊆ R ∧ 8 ≤ D.card + (actual G p i).card ∧
    ∀ y ∈ D, y ∈ assigned G p ∧ covered G p q.B ⊆ covered G p ((insert x q.B).erase y)

/-- An additional F row outside the current five allows any original
occupant to be released, even if that occupant is outside F. -/
theorem Ordinary.original_pool (a : Ordinary G q i x R) (m : Reverse.Minimum G)
    (b : Best G p q)
    (extra : Selected G p i → ∃ v ∈ freeRows G p i, v ∉ insert x q.B) :
    ∃ D, Pool G p q i x R D := by
  have g := b.first.toStable
  obtain ⟨mem,active,sub⟩ := a.reference m b
  obtain ⟨U,z,lab⟩ := g.current_label m mem
  have old := g.left.label _ _ _ lab
  refine ⟨R ∩ U,inter_subset_left,?_,?_⟩
  · have le := card_le_card (union_subset sub (actual_in .refl lab))
    have eq := card_union_add_card_inter R U
    rw [(a.record (b.stable m).toGood).four.card_eq,old.four.card_eq] at eq
    omega
  intro y hy
  obtain ⟨yr,yu⟩ := mem_inter.mp hy
  refine ⟨mem_assigned.mpr ⟨i,active,sub yr,.inl (old.sub yu)⟩,?_⟩
  intro j hj
  obtain ⟨sel,v,vf,off⟩ := mem_covered.mp hj
  refine mem_covered.mpr ⟨sel,?_⟩
  by_cases same : i = j
  · subst j
    obtain ⟨w,wf,out⟩ := extra sel
    exact ⟨w,wf,fun h => out (mem_erase.mp h).2⟩
  have ne : v ≠ x := fun e => disjoint_left.mp (g.terminal.actual_apart m g.toReady same)
    mem (e ▸ (mem_freeRows.mp vf).1)
  exact ⟨v,vf,fun h => off ((mem_insert.mp (mem_erase.mp h).2).resolve_left ne)⟩

/-- If every F row lies in the current five, even discarding the one
possible omission and the hole leaves at least two assigned F occupants. -/
theorem Ordinary.pool (a : Ordinary G q i x R) (m : Reverse.Minimum G) (b : Best G p q) :
    ∃ D, Pool G p q i x R D := by
  by_cases extra : Selected G p i → ∃ v ∈ freeRows G p i, v ∉ insert x q.B
  · exact a.original_pool m b extra
  push Not at extra
  obtain ⟨sel,on⟩ := extra
  obtain ⟨mem,active,sub⟩ := a.reference m b
  obtain ⟨z,lab⟩ := a.label
  have g := b.first.toStable
  let D := (freeRows G p i \ omission G p i).erase x
  refine ⟨D,?_,?_,?_⟩
  · intro y hy
    obtain ⟨ne,hit⟩ := mem_erase.mp hy
    have yf := (mem_sdiff.mp hit).1
    exact g.terminal.actual_occupant m g.toReady b.path lab
      (free_subset G p i yf) ((mem_insert.mp (on y yf)).resolve_left ne)
  · have many := sel.2
    obtain ⟨v,vf⟩ := card_pos.mp (show 0 < (freeRows G p i).card by omega)
    rw [(mem_freeRows.mp vf).2.1]
    have eq := card_sdiff_add_card_inter (freeRows G p i) (omission G p i)
    have bound := (card_le_card (inter_subset_right (s₁ := freeRows G p i))).trans (omission_le G p i)
    have le := card_le_card (show freeRows G p i \ omission G p i ⊆ insert x D by
      intro y hy
      by_cases e : y = x
      · exact mem_insert.mpr (.inl e)
      exact mem_insert_of_mem (mem_erase.mpr ⟨e,hy⟩))
    have := card_insert_le x D
    omega
  intro y hy
  have hit := (mem_erase.mp hy).2
  have yf := (mem_sdiff.mp hit).1
  exact ⟨mem_assigned.mpr ⟨i,active,free_subset G p i yf,.inr (.inr ⟨sel,hit⟩)⟩,
    g.release_coverage m mem (fun _ => yf) q.B⟩

end BK9.V3.Partition
