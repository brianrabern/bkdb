import TreeShore

/-! # What a lost release leaves in the common graph -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {x y w z : V} {R Q D E : Finset V}
open BK9.V3
variable {J : SimpleGraph V} [DecidableRel J.Adj] {W X Y C T : Finset V}
    {K : Holds V} {u v : V}


theorem untouched (m : Reverse.Minimum G) (p : Primary G X Y) (rx : Release G X x)
    (c : C ∈ counted G (X.erase x)) (uc : u ∈ C) : ¬ G.Adj x u := by
  have a := c
  rw [← (p.opposite (m.degree_le _) rx.1 rx.2).2.2] at a
  intro e
  exact notMem_erase x X ((mem_counted.mp c).1 ((mem_counted.mp a).2.2 u uc x rx.1 e.symm))

theorem blocked_tree (p : Primary G X Y) (vx : v ∈ X)
    (five : degIn G X v = 5) (lost : ¬ Release G X v) :
    ∃ C ∈ counted G (X.erase v), ∃ u ∈ C, G.Adj v u := by
  by_contra! no
  have sub := anchors_subset_erase G X v
  have gain := uncounted_gain (notMem_erase v X) sub (G := G) (by
    intro D hd
    exact Finset.disjoint_left.mpr fun _ h a => no _ hd _ h (mem_anchors.mp a).2)
  have eq : anchors G (anchors G X v) v = anchors G X v :=
    Subset.antisymm (filter_subset ..) fun _ h => mem_anchors.mpr ⟨h,(mem_anchors.mp h).2⟩
  unfold degIn at gain five
  rw [eq,five,insert_erase vx] at gain
  exact lost ⟨vx,le_antisymm (p.saving vx) gain⟩

omit [Fintype V] [DecidableRel G.Adj] in
theorem tree_face (t : Partition.Tree G C) (wc : w ∈ C) :
    ∃ A, Face G C A ∧ w ∈ A := by
  induction t with
  | node f ext =>
    obtain ⟨D,five,sub⟩ := ext
    obtain ⟨z,zd,out⟩ := exists_mem_notMem_of_card_lt_card (lt_of_eq_of_lt f.card_eq (by
      rw [five.card_eq]; decide) : _ < D.card)
    exact ⟨_,⟨Subset.rfl,f,z,fun _ h => five.isClique zd (sub h) (fun e => out (e.symm ▸ h))⟩,wc⟩
  | join _ _ _ l r =>
    rcases mem_union.mp wc with a | a
    · obtain ⟨A,f,h⟩ := l a
      exact ⟨_,⟨f.sub.trans subset_union_left,f.four,f.extendsTo⟩,h⟩
    obtain ⟨A,f,h⟩ := r a
    exact ⟨_,⟨f.sub.trans subset_union_right,f.four,f.extendsTo⟩,h⟩

/-- An omitted own four through a clear release must contain every
same-side completion of its opposite four. -/
theorem through_clear (m : Reverse.Minimum G) (cs : Complete G s) (a : P.Backed G s)
    (rw : Release G (s b) w) (off : P.clear G s b w)
    (vs : v ∈ s b) (cv : Completes G (anchors G (s (!b)) w) v)
    (f : Face G (s b) R) (wr : w ∈ R) : v ∈ R := by
  have no : ¬ P b (carrier G R) := fun h => off R f h wr
  obtain ⟨D,h,eq⟩ := a.cover cs f.sub f.four (contained G R) no
  obtain ⟨z,c⟩ := f.extendsTo
  have zq := opposite_mem cs f wr c
  have zh : z ∈ D ∩ s (!b) := (mem_union.mp (eq ▸
    mem_union_left D (mem_carrier.mpr (.inr c)) : z ∈ R ∪ D ∩ s (!b))).resolve_left c.outside
  obtain ⟨g,id⟩ := h.occupants (cs b).1.right
  have same := rigid m.degree_le (cs b).1 rw g.sub g.four (not_disjoint_iff.mpr ⟨z,zh,zq⟩)
  rw [same] at id
  have vd : v ∈ D := id ▸ mem_carrier.mpr (.inr cv)
  exact (mem_union.mp (eq ▸ mem_union_right (carrier G R) vd : v ∈ R ∪ D ∩ s (!b))).resolve_right
    fun h => Finset.disjoint_left.mp (cs b).1.disj vs (mem_inter.mp h).2

/-- Once both deletions have been made, any branch meeting the
deleted vertex also meets the departing one, and conversely. -/
theorem also_touches (m : Reverse.Minimum G) (p : Primary G X Y) (rv : Release G X v)
    (c : C ∈ counted G ((X.erase x).erase v)) (uc : u ∈ C) (vu : G.Adj v u) :
    ∃ z ∈ C, G.Adj x z := by
  by_contra! no
  apply untouched m p rv (C := C) _ uc vu
  rw [erase_right_comm] at c
  obtain ⟨a,t,h⟩ := mem_counted.mp c
  refine mem_counted.mpr ⟨a.trans (erase_subset ..),t,?_⟩
  intro z hz y hy e
  exact h z hz y (mem_erase.mpr ⟨fun eq => no z hz (eq ▸ e.symm),hy⟩) e

omit [Fintype V] in
/-- A tree rooted at the entrant has one branch for each neighbour
outside its root four. These branches have different single contacts. -/
theorem two_branches (c : C ∈ counted G (insert w T)) (wc : w ∈ C)
    (out : w ∉ T) (five : degIn G T w = 5) :
    ∃ A ∈ counted G T, ∃ B ∈ counted G T, A ≠ B ∧
      (∃ a ∈ A, G.Adj w a) ∧ (∃ b ∈ B, G.Adj w b) := by
  obtain ⟨sub,t,closed⟩ := mem_counted.mp c
  obtain ⟨R,rs,f,wr,branch⟩ := t.root wc
  have many : 1 < (anchors G T w \ (R.erase w)).card := by
    have h := card_le_card (inter_subset_right : anchors G T w ∩ R.erase w ⊆ R.erase w)
    rw [card_erase_of_mem wr,f.card_eq] at h
    have num := card_sdiff_add_card_inter (anchors G T w) (R.erase w)
    unfold degIn at five
    omega
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp many
  have find {z} (hz : z ∈ anchors G T w \ (R.erase w)) :
      ∃ D ∈ counted G T, z ∈ D ∧ G.Adj w z ∧ ∀ y ∈ D, G.Adj w y → y = z := by
    obtain ⟨h,no⟩ := mem_sdiff.mp hz
    obtain ⟨zt,e⟩ := mem_anchors.mp h
    obtain ⟨D,hd,k,u⟩ := (branch z (closed w wc z (mem_insert_of_mem zt) e)
      (fun h => no (mem_erase.mpr ⟨e.ne.symm,h⟩)) e).lost out closed sub e
    exact ⟨D,(mem_sdiff.mp hd).1,k,e,u⟩
  obtain ⟨A,hA,am,ea,only⟩ := find ha
  obtain ⟨B,hB,bm,eb,_⟩ := find hb
  exact ⟨A,hA,B,hB,fun e => ne (only b (e.symm ▸ bm) eb).symm,⟨a,am,ea⟩,b,bm,eb⟩

#print axioms through_clear
#print axioms two_branches
end ThreeEdges.Support.Policy
