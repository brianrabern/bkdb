import RowMoves

/-! # Two deleted vertices and a tree of fours -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {x y w z : V} {R Q D E : Finset V}
open BK9.V3
variable {J : SimpleGraph V} [DecidableRel J.Adj] {W X Y C T : Finset V}
    {K : Holds V} {u v : V}


omit [Fintype V] [DecidableEq V] in
private theorem cross_one {A B : Finset V} (h : Partition.Bridge G A B u v)
    (sub : D ⊆ B) (xa : x ∈ A) : degIn G D x ≤ 1 := by
  apply card_le_one.mpr
  intro y hy z hz
  obtain ⟨yd,xy⟩ := mem_anchors.mp hy
  obtain ⟨zd,xz⟩ := mem_anchors.mp hz
  exact (h.only x xa y (sub yd) xy).2.trans (h.only x xa z (sub zd) xz).2.symm

omit [Fintype V] in
/-- Nine vertices or five contacts inside a tree require at least three occupied blocks. -/
theorem sparse_eight (tree : Partition.Tree G C) (inc : T ⊆ C) (xt : x ∈ T)
    (many : 9 ≤ T.card ∨ 5 ≤ degIn G T x) : incidences G T + 8 ≤ 4 * T.card := by
  induction tree with
  | node four =>
    have := deg_le_erase (G := G) xt
    have := (card_le_card inc).trans four.card_eq.le
    omega
  | @join A B p q a d h ih jh =>
    by_cases l : T ⊆ A
    · exact ih l
    by_cases r : T ⊆ B
    · exact jh r
    obtain ⟨y,yt,na⟩ := not_subset.mp l
    obtain ⟨z,zt,nb⟩ := not_subset.mp r
    have left : (T ∩ A).Nonempty :=
      ⟨_,mem_inter.mpr ⟨zt,(mem_union.mp (inc zt)).resolve_right nb⟩⟩
    have right : (T ∩ B).Nonempty :=
      ⟨_,mem_inter.mpr ⟨yt,(mem_union.mp (inc yt)).resolve_left na⟩⟩
    have eq : T ∩ A ∪ T ∩ B = T := by rw [← inter_union_distrib_left,inter_eq_left.mpr inc]
    have dis : Disjoint (T ∩ A) (T ∩ B) := h.disj.mono inter_subset_right inter_subset_right
    have size := card_union_of_disjoint dis
    have bound := h.incidence_bound (C := T ∩ A) (D := T ∩ B) inter_subset_right inter_subset_right
    rw [eq] at size bound
    have deg := degIn_union (G := G) dis x
    rw [eq] at deg
    obtain ⟨al,ah⟩ := a.sparse inter_subset_right left
    obtain ⟨bl,bh⟩ := d.sparse inter_subset_right right
    rcases many with big | five
    · omega
    rcases mem_union.mp (inc xt) with xa | xb
    · have := cross_one h (show T ∩ B ⊆ B from inter_subset_right) xa
      have := deg_le_erase (G := G) (mem_inter.mpr ⟨xt,xa⟩)
      omega
    have := cross_one h.symm (show T ∩ A ⊆ A from inter_subset_right) xb
    have := deg_le_erase (G := G) (mem_inter.mpr ⟨xt,xb⟩)
    omega

/-- A common neighbour in the witness is a release. Its three block
mates need not themselves be in the witness. After deleting the neighbour,
a counted tree would have to complete their triangle a second time. -/
theorem shared_release (m : Reverse.Minimum G) (p : Primary G X Y)
    (j : Witness G X J W) (xw : x ∈ W) (vw : v ∈ W) (ne : x ≠ v)
    (c : C ∈ counted G ((X.erase x).erase v)) (uc : u ∈ C) (uw : u ∈ W)
    (ux : G.Adj u x) (uv : G.Adj u v) : Release G X u := by
  obtain ⟨sub,tree,closed⟩ := mem_counted.mp c
  obtain ⟨A,ac,f,ua,_⟩ := tree.root uc
  let S := insert x (insert v (A.erase u))
  have out {t} (h : t ∈ C) : t ≠ v ∧ t ≠ x ∧ t ∈ X := by simpa using sub h
  have va : v ∉ A := fun h => (out (ac h)).1 rfl
  have xa : x ∉ A := fun h => (out (ac h)).2.1 rfl
  have sz : (A.erase u).card = 3 := by rw [card_erase_of_mem ua,f.card_eq]
  have size : S.card = 5 := by simp [S,ne,xa,va,sz]
  have see : Completes G S u := by
    intro z hz
    rcases mem_insert.mp hz with rfl | h
    · exact ux
    rcases mem_insert.mp h with rfl | h
    · exact uv
    exact f.isClique ua (mem_erase.mp h).2 (mem_erase.mp h).1.symm
  have xs : S ⊆ X := insert_subset (j.sub xw) (insert_subset (j.sub vw)
    (fun _ h => (out (ac (mem_erase.mp h).2)).2.2))
  have inc : S ⊆ X.erase u := fun _ h => mem_erase.mpr ⟨(see _ h).ne.symm,xs h⟩
  have far (D) (hd : D ∈ counted G (X.erase u)) : Disjoint D S := by
    have sep := j.remainder p (m.degree_le _) uw hd
    have inside : D ⊆ (X.erase x).erase v := by
      intro t ht
      have h := mem_erase.mp ((mem_counted.mp hd).1 ht)
      have no : t ∉ W := fun tw => Finset.disjoint_left.mp sep ht (mem_erase.mpr ⟨h.1,tw⟩)
      exact mem_erase.mpr ⟨fun e => no (e.symm ▸ vw),mem_erase.mpr
        ⟨fun e => no (e.symm ▸ xw),h.2⟩⟩
    apply Finset.disjoint_left.mpr
    intro t ht hs
    have h := mem_erase.mp (inside ht)
    have ta := (mem_insert.mp ((mem_insert.mp hs).resolve_left (mem_erase.mp h.2).1)).resolve_left h.1
    obtain ⟨ds,dt,dc⟩ := mem_counted.mp hd
    have tri := f.erase_of_mem ua
    have ad := clique_closed dc ((erase_subset_erase u (show A ⊆ X from
      fun _ h => (out (ac h)).2.2))) tri.isClique ta ht
    obtain ⟨B,bd,g,all⟩ := dt.clique_inside ht
    have tb := all _ ad tri.isClique sz.ge ta ta
    have bc := clique_closed closed (bd.trans inside) g.isClique tb (ac (mem_erase.mp ta).2)
    have eq := tree.fours f g ac bc (mem_erase.mp ta).2 tb
    exact notMem_erase u X (ds (bd (eq ▸ ua)))
  have gain := uncounted_gain (notMem_erase u X) inc far
  have eq : anchors G S u = S := Subset.antisymm (filter_subset ..)
    (fun _ h => mem_anchors.mpr ⟨h,see _ h⟩)
  unfold degIn at gain
  rw [insert_erase (j.sub uw),eq,size] at gain
  exact ⟨j.sub uw,le_antisymm (p.saving (j.sub uw)) gain⟩

#print axioms shared_release
end ThreeEdges.Support.Policy
