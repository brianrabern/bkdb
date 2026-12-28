import ShoreCapacity

/-! # Build the actual walk used in the three-edge count -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {x y w z : V} {R Q D E : Finset V}
open BK9.V3
variable {J : SimpleGraph V} [DecidableRel J.Adj] {W X Y C T : Finset V}
    {K : Holds V} {u v : V}

open Relation
variable {U L : Finset V} {t : Sides V}

theorem Domain.adjacent (sel : P.Selected G r K) (a : P.Domain G r K b D U s)
    (xu : x ∈ U) (yu : y ∈ U) (ne : x ≠ y) : G.Adj x y := by
  rcases a.roster with ⟨pl,nm⟩ | ⟨E,e,d,all⟩
  · obtain ⟨i,E,n,h,_⟩ := pl x xu
    have eq := Prod.mk.inj (Option.some.inj (n.symm.trans (nm x xu)))
    obtain ⟨rfl,rfl⟩ := eq
    exact h y (name_spec (nm _ yu)).2 ne.symm
  have c := sel.best.1 b
  rcases c.2 x with h | h
  · obtain ⟨f,id⟩ := e.occupants c.1.left
    exact f.sees (mem_inter.mpr ⟨(all _ xu).2.1,h⟩) (id.ge (all _ yu).2.1) ne.symm
  obtain ⟨f,id⟩ := d.occupants c.1.right
  exact f.sees (mem_inter.mpr ⟨(all _ xu).2.2,h⟩) (id.ge (all _ yu).2.2) ne.symm

/-- R is the row immediately after the exchange. Its members keep
their reverse trials until a witness touches the old shore. -/
theorem Domain.walk (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (a : P.Domain G r K b D U s) (sink : Sink (P.Move G r K b) s)
    (j : Witness G (s b) J W) (xw : x ∈ W)
    (slack : ∀ v ∈ W, Release G (s b) v → v ∉ L → 5 ≤ degIn G W v)
    (xu : x ∈ U) (yw : y ∈ W.erase x) (ry₀ : Release G (s b) y)
    (xy : G.Adj x y) (sees : ∀ v ∈ R, v ≠ y → G.Adj v y)
    (move : P.Move G r K b s t) (out : x ∉ t b) (stay : W.erase x ⊆ t b)
    (row : R ⊆ U) (here : R ⊆ t b) :
    ∃ p : ThreeEdges.Walk G (W.erase x) L x, ∀ v ∈ R, p.trial v x := by
  let step := P.Move G r K b
  let kept (u : Sides V) := ReflTransGen step s u ∧ x ∉ u b ∧ W.erase x ⊆ u b ∧ R ⊆ u b
  have path : ReflTransGen step s t := .single move
  have initial : kept t := ⟨path,out,stay,here⟩
  refine ⟨⟨Sides V,step,t,s,sink t path,fun u => u b,j.sub xw,notMem_erase _ _,kept,
    initial,fun _ k => k.2.1,fun _ k => k.2.2.1,y,yw,fun v w => v ∈ R ∧ w = x,?_⟩,
    fun _ h => ⟨h,rfl⟩⟩
  intro u z k e
  obtain ⟨reach,away,inside,remain⟩ := k
  have dom := a.along m sel reach
  have ys := inside yw
  have ry : Release G (u b) y := by
    classical
    by_contra no
    exact (mem_filter.mp (fixed_sub m sel reach (mem_filter.mpr ⟨ys,no⟩))).2 ry₀
  have xs := ((dom.cur.1.1.1 b).2 x).resolve_left away
  have path' := reach.tail e
  obtain ⟨F,dec₀,T,v,w,d,rfl,next⟩ := e
  by_cases touch : y ∈ T ∨ ∃ z ∈ W.erase x, z ∈ T
  · right
    refine ⟨T,F,W.erase x ∪ R ∪ T,d.witness.critical,d.witness.edges,d.witness.sub,touch,
      subset_union_left.trans subset_union_left,subset_union_right,
      fun _ h => mem_union_left _ (mem_union_right _ h.1),
      by
        intro dec v h
        have eq : dec = dec₀ := Subsingleton.elim ..
        subst dec
        exact (card_le_card (d.witness.anchors_le v)).trans
          (d.witness.upper (dom.cur.1.1.1 b).1 (m.degree_le _) h),
      fun _ h => overlap_capacity m sel a.cur dom.cur sink reach j xw slack inside yw ry remain sees d.witness h,?_⟩
    rintro l _ ⟨hl,rfl⟩ z hz ne adj
    exact (dom.trial m sel (row hl) (remain hl) xu xs).sees m sel d.witness hz ne adj
  have no : v ∉ W.erase x := fun h => touch (.inr ⟨v,h,d.mem⟩)
  have diff : y ≠ v := fun e => no (e ▸ yw)
  have miss : ¬ G.Adj v y := fun h => touch (.inl (d.all_contacts m ys h).1)
  have vr : v ∉ R := fun h => miss (sees _ h diff.symm)
  have wx : w ≠ x := fun e => miss ((d.meets m sel ry diff).mpr
    (e.symm ▸ xy))
  left
  refine ⟨path',?_,?_,?_⟩ <;> simp only [exchange,↓reduceIte]
  · simp [wx.symm,away]
  · exact fun _ h => mem_insert_of_mem (mem_erase.mpr ⟨fun e => no (e ▸ h),inside h⟩)
  exact fun _ h => mem_insert_of_mem (mem_erase.mpr ⟨fun e => vr (e ▸ h),remain h⟩)

#print axioms Domain.walk
end ThreeEdges.Support.Policy
