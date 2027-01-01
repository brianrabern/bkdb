import BlankExchanges

/-! # Each exit is blocked from moving to the opposite side -/
namespace ThreeEdges.OneBlank
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition BK9.V3.Static GallaiForest
open ThreeEdges.Support.Policy
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj]
  {X Y U D S W A B Q T : Finset V} {x y u v z : V}

variable (p : Best G X Y x) (m : Reverse.Minimum G)
    (free : Free G (insert x X))

include p m free in
theorem Best.blocked (k : z ∈ X) (d : degIn G (insert x X) z = 5) :
    degIn G Y z = 4 ∧ ¬ ColOn G (insert z Y) 4 := by
  have zx : z ≠ x := fun e => p.off (e ▸ k)
  have o := Finset.disjoint_left.mp p.dis k
  have cap := p.bound m z
  suffices h : ¬ ColOn G (insert z Y) 4 from
    ⟨le_antisymm (by omega) (le_of_not_gt fun l => h (add_four p.right l)),h⟩
  intro col
  have q : Pair G (X.erase z) (insert z Y) x := by
    refine ⟨p.left.mono (erase_subset ..),col,fun h => p.off (mem_of_mem_erase h),
      fun h => p.out ((mem_insert.mp h).resolve_left zx.symm),
      disjoint_insert_right.mpr ⟨notMem_erase _ _,p.dis.mono_left (erase_subset ..)⟩,?_⟩
    intro a
    have := p.cover a
    simp only [mem_erase,mem_insert]
    tauto
  have l := p.least _ _ _ q
  rw [edges_insert o] at l
  have a := edges_erase (G := G) k
  have b := K6Free.degIn_insert_of_notMem (G := G) (x := z) p.off
  have e : G.Adj z x := by
    by_contra n
    simp only [n,↓reduceIte] at b
    omega
  rw [ite_eq_left e] at b
  have r : Best G (X.erase z) (insert z Y) x := by
    refine ⟨q,fun A B v h => ?_⟩
    rw [edges_insert o]
    exact le_trans (by omega : _ ≤ edges G X + edges G Y) (p.least _ _ _ h)
  have after := r.clean_five m (free.mono (insert_subset_insert _ (erase_subset ..)))
  have before := p.clean_five m free
  have := degIn_erase_lt k e.symm
  omega

include p m free in
theorem Best.uniform (k : z ∈ X) (d : degIn G (insert x X) z = 5)
    (yq : y ∈ places G (insert x Y)) (ne : y ≠ x) (zy : G.Adj z y) :
    ∀ u ∈ places G (insert x Y), G.Adj z u := by
  have four := (p.clean_five m free).2
  obtain ⟨cl,s,c⟩ := p.flip.four_side m four
  have q := (p.flip.swing m four yq).flip
  have hi := q.cap m (mem_insert_of_mem k)
  have a := K6Free.degIn_insert_of_notMem (G := G) (x := z) q.off
  have b := K6Free.degIn_insert_of_notMem (G := G) (x := z) p.off
  have zx : G.Adj z x := by
    by_contra n
    simp only [zy,n,↓reduceIte] at a b
    omega
  obtain ⟨sz,bad⟩ := p.blocked m free k d
  obtain ⟨W,sub,J,l,g,_⟩ := exists_criticalOn bad
  let _ := Classical.decRel J.Adj
  have j : Witness G (insert z Y) J W := ⟨sub,l,g⟩
  have o := Finset.disjoint_left.mp p.dis k
  have zz : z ∈ W := places_sub g.bad l sub (mem_filter.mpr
    ⟨mem_insert_self ..,by rw [erase_insert o];exact p.right⟩)
  have inc : anchors J W z ⊆ anchors G Y z := by
    intro v h
    obtain ⟨i,e⟩ := mem_anchors.mp h
    exact mem_anchors.mpr ⟨(mem_insert.mp (sub i)).resolve_left e.ne.symm,l e⟩
  have eq := eq_of_subset_of_card_le inc (sz.le.trans (g.min_degree zz))
  have yi := (mem_insert.mp (s yq)).resolve_left ne
  have yw := (mem_anchors.mp (eq.ge (mem_anchors.mpr ⟨yi,zy⟩))).1
  have all : anchors G Y z ⊆ (places G (insert x Y)).erase x := by
    intro u h
    obtain ⟨i,e⟩ := mem_anchors.mp h
    have uw := (mem_anchors.mp (eq.ge h)).1
    have path := g.two_connected.2 z zz _ (mem_erase.mpr ⟨zy.ne.symm,yw⟩)
      _ (mem_erase.mpr ⟨e.ne.symm,uw⟩)
    refine mem_erase.mpr ⟨fun a => p.out (a ▸ i),?_⟩
    clear uw h e i
    induction path with
    | refl => exact yq
    | tail _ step ih =>
      have r := mem_erase.mp step.2
      exact c _ ih _ (mem_insert_of_mem ((mem_insert.mp (sub r.2)).resolve_left r.1)) (l step.1)
  have card : ((places G (insert x Y)).erase x).card = 4 := by
    rw [card_erase_of_mem (here p.toPair.flip),cl.2]
  have same := eq_of_subset_of_card_le all (card.le.trans sz.ge)
  intro u i
  by_cases a : u = x
  · exact a.symm ▸ zx
  exact (mem_anchors.mp (same.ge (mem_erase.mpr ⟨a,i⟩))).2

include p m in
theorem Best.exit_five (j : Witness G (insert x X) J W)
    (k : z ∈ exits G X (W.erase x)) : z ∈ X ∧ degIn G (insert x X) z = 5 := by
  obtain ⟨a,t⟩ := mem_filter.mp k
  have zw := mem_of_mem_erase a
  have i := (mem_insert.mp (j.sub zw)).resolve_left (mem_erase.mp a).1
  have h : Disjoint W (X \ W.erase x) := by
    apply Finset.disjoint_left.mpr
    intro w l r
    obtain ⟨b,n⟩ := mem_sdiff.mp r
    exact n (mem_erase.mpr ⟨fun e => p.off (e ▸ b),l⟩)
  have sub : W ∪ (X \ W.erase x) ⊆ insert x X :=
    union_subset j.sub (sdiff_subset.trans (subset_insert x X))
  have cap := degIn_mono (G := G) sub z
  rw [degIn_union h] at cap
  have low : 4 ≤ degIn G W z := (j.critical.min_degree zw).trans (card_le_card (j.anchors_le z))
  exact ⟨i,le_antisymm (p.cap m (j.sub zw)) (by omega)⟩

include p m free in
theorem Best.exit_opposite (j : Witness G (insert x X) J W)
    (k : z ∈ exits G X (W.erase x)) :
    degIn G Y z = 4 ∧ ¬ ColOn G (insert z Y) 4 ∧
    (∀ y ∈ places G (insert x Y), y ≠ x → G.Adj z y →
      ∀ u ∈ places G (insert x Y), G.Adj z u) := by
  obtain ⟨i,d⟩ := p.exit_five m j k
  exact ⟨(p.blocked m free i d).1,(p.blocked m free i d).2,fun _ => p.uniform m free i d⟩

#print axioms Best.exit_opposite
end ThreeEdges.OneBlank
