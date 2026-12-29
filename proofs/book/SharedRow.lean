import SharedPairs

/-! # At most one stationary row member can be shared -/
namespace ThreeEdges.Support.Policy.Offer
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition BK9.V3.Static
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {K : Holds V} {Y W : Finset V} {w i j z u v : V}
    {o : P.Offer G r K s b w W}

theorem Shared.pair (h : o.Shared Y u) : ∃ i j, o.Between Y u i j := by
  obtain ⟨e,i,j,D,A,g,f,n,x,xd,ux,y,ya,uy⟩ := h
  exact ⟨i,j,e,n,⟨D,g,x,xd,ux⟩,A,f,y,ya,uy⟩

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (p : P.BestPaint G r K s b Y) (blank : o.high ∈ s b \ Y)
include m sel p blank

/-- This holds even if the two universal neighbours are joined
through fixed vertices of the common graph instead of by an edge. -/
theorem Shared.unique (a : o.Shared Y u) (d : o.Shared Y v)
    (joined : o.Joined Y u v) (all : ∀ t ∈ o.options, G.Adj t u ∧ G.Adj t v) :
    u = v := by
  obtain ⟨i,j,h⟩ := a.pair
  obtain ⟨k,l,g⟩ := d.pair
  have same := h.same_pair m sel p blank g joined
  have fresh : 2 < o.options.card := by
    have off : o.high ∉ o.pool := fun a => (o.sibling _ a).away (o.ready.here o.hrow)
    rw [options,card_insert_of_notMem off,o.ready.size]
    exact o.size
  obtain ⟨t,ht,out⟩ := exists_mem_notMem_of_card_lt_card
    (lt_of_le_of_lt (show ({i,j} : Finset V).card ≤ 2 from card_le_two) fresh)
  obtain ⟨cur,sub,_,rt,bad⟩ := o.option_data m sel p blank ht
  obtain ⟨T,kT,J,le,c,_⟩ := exists_criticalOn bad
  have f : Witness G (o.atOption t b) J T := ⟨kT.trans sub,le,c⟩
  have tt : t ∈ T := by
    by_contra miss
    exact c.bad (colOn_of_subgraph p.paint
      (fun _ x => (mem_insert.mp (kT x)).resolve_left (by rintro rfl; exact miss x))
      (fun _ _ _ _ e => le e))
  have uf : u ∉ T := fun x => out (h.only m sel p blank ht f kT x)
  have vf : v ∉ T := fun x => out (same.ge (g.only m sel p blank ht f kT x))
  by_contra ne
  have five := ((cur.1.1.1 b).1.opposite (m.degree_le _) rt.1 rt.2).1
  have many := card_le_card (show insert u (insert v (anchors G T t)) ⊆
      anchors G (o.atOption t b) t from
    insert_subset (mem_anchors.mpr ⟨sub (mem_insert_of_mem (o.outside_sub h.mem)),(all t ht).1⟩)
      (insert_subset (mem_anchors.mpr ⟨sub (mem_insert_of_mem (o.outside_sub g.mem)),(all t ht).2⟩)
        (filter_subset_filter _ f.sub)))
  rw [card_insert_of_notMem (by simp [ne,mem_anchors,uf]),
    card_insert_of_notMem (by simp [mem_anchors,vf])] at many
  have four := f.lower tt
  unfold degIn at five four
  omega

theorem shared_row (a : o.Shared Y u) (d : o.Shared Y v)
    (ur : u ∈ o.row) (vr : v ∈ o.row) : u = v := by
  by_contra ne
  have h (y) (r : y ∈ o.row) (s : o.Shared Y y) (t) (k : t ∈ o.options) : G.Adj t y := by
    have p' : y ∈ Y := o.outside_sub s.1
    rcases mem_insert.mp k with rfl|away
    · exact o.ready.domain.adjacent sel (mem_union_left _ o.hrow) (mem_union_left _ r)
        (fun e => (mem_sdiff.mp blank).2 (e.symm ▸ p'))
    exact o.ready.domain.adjacent sel (mem_union_right _ away) (mem_union_left _ r)
      (fun e => (o.sibling _ away).away (e.symm ▸ p.sub p'))
  exact ne (a.unique m sel p blank d (.inl (o.ready.domain.adjacent sel
    (mem_union_left _ ur) (mem_union_left _ vr) ne)) (fun t k => ⟨h _ ur a t k,h _ vr d t k⟩))

#print axioms Shared.unique
#print axioms shared_row
end ThreeEdges.Support.Policy.Offer
