import ArrowTriangle

/-! # The active cap excludes a directed triangle over a five -/

namespace BK9.V3.ProtectedReduction
open Finset SimpleGraph HighLabels
variable {V : Type*} [DecidableEq V] {J K : SimpleGraph V}
    [DecidableRel J.Adj] [DecidableRel K.Adj]
    {S R : Finset V} {P : Finset (Finset V)} {t : V → Finset V} {m : V → V}
    {x y z a u v : V} (p : ProtectedReduction J S P t m K R)
    (edge : DisplayEdges J S P m) (lone : LoneHighContact J S P)
    (size : R.card = 5)
omit [DecidableRel K.Adj] in

theorem cycle_contact (hx : x ∈ protectedSet J S P) (hy : y ∈ protectedSet J S P)
    (hz : z ∈ protectedSet J S P) (xy : Arrow J m x y) (yz : Arrow J m y z)
    (rep : markRep (protectedSet J S P) m y a) : MixedEnd J S P m a := by
  rcases rep with rfl | ⟨_,rfl⟩
  · exact ⟨_,hy,z,hz,yz,.inl rfl⟩
  · exact ⟨x,hx,y,hy,xy,.inr rfl⟩

include p edge lone size

theorem no_arrow_five (small : SmallParents S P)
    (hx : x ∈ protectedSet J S P) (hy : y ∈ protectedSet J S P) :
    ¬ Arrow J m x y := by
  intro xy
  let Z := protectedSet J S P
  have ne : x ≠ y := fun eq => p.not_loop hx (eq.symm ▸ xy)
  have large : 2 < Z.card := by
    have sub : ({x,y} : Finset V) ⊆ Z := insert_subset hx (singleton_subset_iff.mpr hy)
    have le := card_le_card sub
    rw [card_pair ne] at le
    by_contra! b
    have eq : P.card = 2 := p.label_count.trans (by change Z.card = 2; omega)
    have := p.size_labels
    exact small.thirteen (by omega) eq
  obtain ⟨z,hz,out⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x,y} : Finset V).card < Z.card by rw [card_pair ne]; exact large)
  simp only [mem_insert,mem_singleton,not_or] at out
  have xz := Ne.symm out.1
  have yz := Ne.symm out.2
  have cl := p.critical.five_clique size
  have mc : CliqueOn K Z := fun _ h _ k e => cl _ (p.marks h) _ (p.marks k) e
  obtain ⟨arrow,back,eq⟩ := p.directed_triangle edge mc lone hx hy hz xy xz yz
  have three : Z.card = 3 := card_eq_three.mpr ⟨_,_,_,ne,xz,yz,eq⟩
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (R \ Z).card by
    rw [card_sdiff_of_subset p.marks,size,three]; decide)
  have low := p.residual_low cl hu size
  obtain ⟨a,xa,ua⟩ := p.residual_tip cl hu hx
  obtain ⟨b,yb,ub⟩ := p.residual_tip cl hu hy
  obtain ⟨c,zc,uc⟩ := p.residual_tip cl hu hz
  exact edge.active low (p.tips_distinct hx hy ne xa yb) (p.tips_distinct hx hz xz xa zc)
    (p.tips_distinct hy hz yz yb zc) (cycle_contact hz hx hy back xy xa)
    (cycle_contact hx hy hz xy arrow yb) (cycle_contact hy hz hx arrow back zc) ua ub uc

end BK9.V3.ProtectedReduction
