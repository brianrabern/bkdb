import Partition.Exterior

/-! # A353 v2 IV §2. Adding a clique to an exterior -/

namespace BK9.V3.Partition

open Finset

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {A Q C : Finset V}

noncomputable def rooted (G : SimpleGraph V) (A Q : Finset V) := by
  classical
  exact (counted G (Q ∪ A)).filter fun C => Q ⊆ C

@[simp] theorem mem_rooted : C ∈ rooted G A Q ↔ C ∈ counted G (Q ∪ A) ∧ Q ⊆ C := by
  classical
  simp [rooted]

theorem rooted_le_one (G : SimpleGraph V) (A : Finset V) (hq : Q.Nonempty) :
    (rooted G A Q).card ≤ 1 := by
  obtain ⟨x, hx⟩ := hq
  apply card_le_one.mpr
  intro C hc D hd
  obtain ⟨c, sub⟩ := mem_rooted.mp hc
  obtain ⟨d, sub'⟩ := mem_rooted.mp hd
  exact counted_unique c d (sub hx) (sub' hx)

theorem new_rooted (d : Disjoint Q A) (clique : G.IsClique (Q : Set V)) (hq : Q.Nonempty) :
    counted G (Q ∪ A) \ counted G A = rooted G A Q := by
  ext C
  rw [mem_sdiff, mem_rooted]
  refine and_congr_right fun hc => ?_
  obtain ⟨sub, tree, closed⟩ := mem_counted.mp hc
  constructor
  · intro old
    by_cases hit : ∃ x ∈ Q, x ∈ C
    · obtain ⟨x, hx, xc⟩ := hit
      exact clique_closed closed subset_union_left clique hx xc
    exfalso
    apply old
    exact mem_counted.mpr ⟨fun x hx =>
      (mem_union.mp (sub hx)).resolve_left fun h => hit ⟨x,h,hx⟩, tree,
      fun u hu v hv => closed u hu v (mem_union_right _ hv)⟩
  intro inc old
  obtain ⟨x, hx⟩ := hq
  exact disjoint_left.mp d hx ((mem_counted.mp old).1 (inc hx))

variable [DecidableRel G.Adj]

theorem old_touched (d : Disjoint Q A) :
    counted G A \ counted G (Q ∪ A) = touched G A (links G A Q) := by
  ext C
  rw [mem_sdiff, mem_touched]
  refine and_congr_right fun hc => ?_
  obtain ⟨sub, tree, closed⟩ := mem_counted.mp hc
  constructor
  · intro gone
    by_contra no
    apply gone
    refine mem_counted.mpr ⟨sub.trans subset_union_right, tree, ?_⟩
    intro u hu v hv a
    rcases mem_union.mp hv with hq | ha
    · exact (no ⟨(v,u), mem_links.mpr ⟨⟨hq, sub hu⟩, a.symm⟩, hu⟩).elim
    exact closed u hu v ha a
  rintro ⟨e, he, hit⟩ still
  obtain ⟨⟨hq, _⟩, edge⟩ := mem_links.mp he
  have h := (mem_counted.mp still).2.2 e.2 hit e.1 (mem_union_left _ hq) edge.symm
  exact disjoint_left.mp d hq (sub h)

theorem add_clique_count (d : Disjoint Q A) (clique : G.IsClique (Q : Set V))
    (hq : Q.Nonempty) :
    (counted G (Q ∪ A)).card + (touched G A (links G A Q)).card =
      (counted G A).card + (rooted G A Q).card := by
  rw [← old_touched d, ← new_rooted d clique hq]
  have a := card_sdiff_add_card_inter (counted G (Q ∪ A)) (counted G A)
  have b := card_sdiff_add_card_inter (counted G A) (counted G (Q ∪ A))
  rw [inter_comm] at b
  omega

/-- Build the component of a four by adding each singly attached counted
tree across its one edge. Other exterior components need not be counted. -/
theorem grow (d : Disjoint Q A) (tree : Tree G Q)
    (single : ∀ e ∈ links G A Q, Single G A (links G A Q) e)
    (F : Finset (Finset V)) (sub : F ⊆ touched G A (links G A Q)) :
    Tree G (Q ∪ F.biUnion id) := by
  induction F using Finset.induction_on with
  | empty => simpa using tree
  | @insert C F fresh ih =>
    have rest := insert_subset_iff.mp sub
    obtain ⟨hc, e, he, hit⟩ := mem_touched.mp rest.1
    obtain ⟨ct, tc, _⟩ := mem_counted.mp hc
    obtain ⟨T, ht, et, only⟩ := single e he
    have eq := counted_unique ht hc et hit
    subst T
    have sep (D : Finset V) (hd : D ∈ F) : Disjoint D C := by
      apply disjoint_left.mpr
      intro x xd xc
      exact fresh (counted_unique (mem_touched.mp (rest.2 hd)).1 hc xd xc ▸ hd)
    have disj : Disjoint (Q ∪ F.biUnion id) C := by
      apply disjoint_left.mpr
      intro x hx xc
      rcases mem_union.mp hx with xq | h
      · exact disjoint_left.mp d xq (ct xc)
      obtain ⟨D, hd, xd⟩ := mem_biUnion.mp h
      exact disjoint_left.mp (sep D hd) xd xc
    obtain ⟨⟨xq, _⟩, edge⟩ := mem_links.mp he
    rw [biUnion_insert, union_left_comm, union_comm (id C)]
    apply Tree.join (ih rest.2) tc (p := e.1) (q := e.2)
    refine ⟨disj, mem_union_left _ xq, hit, edge, ?_⟩
    intro u hu v hv adj
    rcases mem_union.mp hu with uq | h
    · have eq := only (u,v) (mem_links.mpr ⟨⟨uq, ct hv⟩, adj⟩) hv
      exact ⟨congrArg Prod.fst eq, congrArg Prod.snd eq⟩
    obtain ⟨D, hd, ud⟩ := mem_biUnion.mp h
    have vd := (mem_counted.mp (mem_touched.mp (rest.2 hd)).1).2.2 u ud v (ct hv) adj
    exact (disjoint_left.mp (sep D hd) vd hv).elim

theorem zero_rooted (d : Disjoint Q A) (tree : Tree G Q)
    (zero : charge G A (links G A Q) = 0) :
    (rooted G A Q).Nonempty := by
  let F := touched G A (links G A Q)
  have single := charge_zero.mp zero
  have sub : F.biUnion id ⊆ A := by
    intro u h
    obtain ⟨C, hc, cu⟩ := mem_biUnion.mp h
    exact (mem_counted.mp (mem_touched.mp hc).1).1 cu
  refine ⟨_, mem_rooted.mpr ⟨mem_counted.mpr ⟨union_subset_union (Subset.refl _) sub,
    grow d tree single F (Subset.refl _), ?_⟩, subset_union_left⟩⟩
  intro u hu v hv adj
  rcases mem_union.mp hv with vq | va
  · exact mem_union_left _ vq
  apply mem_union_right
  rcases mem_union.mp hu with uq | ub
  · have hit : (u,v) ∈ links G A Q := mem_links.mpr ⟨⟨uq, va⟩, adj⟩
    obtain ⟨T, ht, vt, _⟩ := single _ hit
    exact mem_biUnion.mpr ⟨T, mem_touched.mpr ⟨ht, (u,v), hit, vt⟩, vt⟩
  obtain ⟨C, hc, cu⟩ := mem_biUnion.mp ub
  have cv := (mem_counted.mp (mem_touched.mp hc).1).2.2 u cu v va adj
  exact mem_biUnion.mpr ⟨C, hc, cv⟩

/-- Conversely, every link from a four inside a counted component is the
unique bridge to a whole counted exterior branch. -/
theorem rooted_zero (d : Disjoint Q A) (four : G.IsNClique 4 Q)
    (h : (rooted G A Q).Nonempty) : charge G A (links G A Q) = 0 := by
  obtain ⟨C, hc⟩ := h
  obtain ⟨count, sub⟩ := mem_rooted.mp hc
  obtain ⟨inSide, tree, closed⟩ := mem_counted.mp count
  apply charge_zero.mpr
  rintro ⟨x,y⟩ he
  have edge : (x ∈ Q ∧ y ∈ A) ∧ G.Adj x y := mem_links.mp he
  obtain ⟨⟨xq, ya⟩, adj⟩ := edge
  have xc := sub xq
  have yc := closed x xc y (mem_union_right _ ya) adj
  obtain ⟨U, uc, uf, xu, exits⟩ := tree.root xc
  have eq := tree.fours four uf sub uc xq xu
  subst U
  obtain ⟨T, tc, tt, no, yt, only⟩ :=
    exits y yc (disjoint_right.mp d ya) adj
  have disj : Disjoint Q T := by
    apply disjoint_left.mpr
    intro v vq vt
    have ne : x ≠ v := fun eq => no (eq.symm ▸ vt)
    have vy := (only x xc no v vt (four.isClique xq vq ne)).2
    exact disjoint_right.mp d ya (vy ▸ vq)
  have ext : T ⊆ A := fun v hv =>
    (mem_union.mp (inSide (tc hv))).resolve_left (disjoint_right.mp disj hv)
  have countedT : T ∈ counted G A := by
    refine mem_counted.mpr ⟨ext, tt, ?_⟩
    intro v vt u ua e
    by_contra miss
    have uc := closed v (tc vt) u (mem_union_right _ ua) e
    exact disjoint_right.mp d ua ((only u uc miss v vt e.symm).1.symm ▸ xq)
  refine ⟨T, countedT, yt, ?_⟩
  rintro ⟨u,v⟩ hf vt
  have data : (u ∈ Q ∧ v ∈ A) ∧ G.Adj u v := mem_links.mp hf
  obtain ⟨⟨uq, _⟩, uv⟩ := data
  have eq := only u (sub uq) (disjoint_left.mp disj uq) v vt uv
  exact Prod.ext eq.1 eq.2

theorem rooted_card (d : Disjoint Q A) (four : G.IsNClique 4 Q) (tree : Tree G Q) :
    (rooted G A Q).card = if charge G A (links G A Q) = 0 then 1 else 0 := by
  split
  · exact le_antisymm (rooted_le_one G A tree.nonempty)
      (card_pos.mpr (zero_rooted d tree ‹_›))
  apply card_eq_zero.mpr
  exact not_nonempty_iff_eq_empty.mp (fun h => ‹charge G A (links G A Q) ≠ 0› (rooted_zero d four h))

end BK9.V3.Partition
