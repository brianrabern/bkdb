import ExteriorHigh

/-! # The rival must leave at least two releasing lows in the exterior -/
namespace ThreeEdges.Support.Policy.Offer
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.V3.Partition Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool} {K : Holds V}
    {Y W D U S T R B : Finset V} {w i j z u : V}
    {J L : SimpleGraph V} [DecidableRel J.Adj] [DecidableRel L.Adj]
    {o : P.Offer G r K s b w W}

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) s)
    (a : o.Erasure S D) (f : o.ReturnOn S i J T)

variable (g : o.ReturnOn S j L R)

def Outlet (G : SimpleGraph V) [DecidableRel G.Adj] (s : Sides V) (b : Bool)
    (U T : Finset V) (J : SimpleGraph V) [DecidableRel J.Adj] (v : V) : Prop :=
  v ∈ U ∧ v ∈ T ∧ v ∉ fixed G s b ∧ degIn J T v = 4 ∧
    ∃ y ∈ U, y ∉ T ∧ G.Adj v y

include m sel sink a f g

/-- An edge in the second witness going out of the first support
is an actual exit there. At each source there is room for only one. -/
theorem ReturnOn.outlet (h : Component G (S \ D) U)
    (v : u ∈ T) (r : u ∈ R.erase j) (zr : z ∈ R) (k : z ∈ U) (off : z ∉ T) (e : L.Adj u z) :
    Outlet G s b U T J u ∧ ∀ y ∈ U, y ∉ T → G.Adj u y → z = y := by
  have zs := (mem_sdiff.mp (h.sub k)).1
  have vs := g.rest r
  have adj := g.wit.edges e
  have d : u ∉ D := fun l => off (f.rim m sel sink a l zs adj).1
  have vu := h.closed _ k _ (mem_sdiff.mpr ⟨vs,d⟩) adj.symm
  have pi := ReflTransGen.single (o.choose_spare m sel f.spare)
  have pj := ReflTransGen.single (o.choose_spare m sel g.spare)
  have cur := (o.ready.domain.along m sel pi).cur
  have now := (o.ready.domain.along m sel pj).cur
  have rel : u ∉ fixed G s b := fun vf => off
    (fixed_keeps m sel now cur ((sink _ pj).trans pi) g.wit f.wit
      (mem_of_mem_erase r) v ((fixed_eq m sel sink pi).ge vf) (a.side zs)
      (.inl zr) adj)
  have ru : Release G (o.afterSwap i b) u := by_contra fun n =>
    rel ((fixed_eq m sel sink pi).le (mem_filter.mpr ⟨f.wit.sub v,n⟩))
  have five := ((cur.1.1.1 b).1.opposite (m.degree_le _) ru.1 ru.2).1
  have inc : insert z (anchors J T u) ⊆ anchors G (o.afterSwap i b) u :=
    insert_subset (mem_anchors.mpr ⟨a.side zs,adj⟩)
      ((f.wit.anchors_le _).trans (filter_subset_filter _ f.wit.sub))
  have eq : insert z (anchors J T u) = anchors G (o.afterSwap i b) u := by
    apply eq_of_subset_of_card_le inc
    rw [card_insert_of_notMem (by simp [mem_anchors,off])]
    exact five.le.trans (Nat.succ_le_succ (f.wit.critical.min_degree v))
  have four := congrArg card eq
  rw [card_insert_of_notMem (by simp [mem_anchors,off])] at four
  refine ⟨⟨vu,v,rel,?_,z,k,off,adj⟩,fun y hy n ey => ?_⟩
  · unfold degIn at five ⊢
    omega
  exact ((mem_insert.mp (eq.ge (mem_anchors.mpr
    ⟨a.side (mem_sdiff.mp (h.sub hy)).1,ey⟩))).resolve_right
      (fun l => n (mem_anchors.mp l).1)).symm

theorem ReturnOn.two_outlets (h : Component G (S \ D) U)
    (diff : j ≠ i) (zr : z ∈ R) (zu : z ∈ U) (fix : z ∈ fixed G s b \ W) (jz : G.Adj j z) :
    2 ≤ ((U ∩ R).filter (Outlet G s b U T J)).card := by
  let B := (R.erase j ∩ U) \ T
  let A := R.erase j \ B
  have bs : B ⊆ R.erase j := sdiff_subset.trans inter_subset_left
  have non : B.Nonempty := ⟨z,mem_sdiff.mpr
    ⟨mem_inter.mpr ⟨mem_erase.mpr ⟨jz.ne.symm,zr⟩,zu⟩,
      fun k => diff (f.private_owner m sel sink g.spare k fix jz)⟩⟩
  obtain ⟨v,d⟩ := a.ne
  have left : A.Nonempty := ⟨v,mem_sdiff.mpr
    ⟨mem_erase.mpr ⟨fun e => (o.sibling j g.spare).away
      (e ▸ mem_of_mem_erase (a.here (a.sub d))),g.contains m sel sink a d⟩,
      fun k => (mem_sdiff.mp k).2 (f.contains m sel sink a d)⟩⟩
  have cur := (o.ready.domain.along m sel (.single (o.choose_spare m sel g.spare))).cur
  have cut := g.wit.critical.erase_cut g.mem (capJ m cur g.wit _ g.mem)
    (sdiff_union_of_subset bs).symm (show Disjoint A B from disjoint_sdiff.symm) left non
  rw [← card_cutEdges] at cut
  have edge (e : V × V) (k : e ∈ cutEdges L A B) :
      Outlet G s b U T J e.1 ∧ ∀ y ∈ U, y ∉ T → G.Adj e.1 y → e.2 = y := by
    obtain ⟨l,r,adj⟩ := mem_cutEdges.mp k
    obtain ⟨p,n⟩ := mem_sdiff.mp l
    obtain ⟨q,off⟩ := mem_sdiff.mp r
    obtain ⟨x,y⟩ := mem_inter.mp q
    have d : e.1 ∉ D := fun u => off
      (f.rim m sel sink a u (g.rest x) (g.wit.edges adj)).1
    have hit := h.closed _ y _ (mem_sdiff.mpr ⟨g.rest p,d⟩) (g.wit.edges adj).symm
    have inside : e.1 ∈ T := by_contra fun k => n (mem_sdiff.mpr ⟨mem_inter.mpr ⟨p,hit⟩,k⟩)
    exact f.outlet m sel sink a g h inside p (mem_of_mem_erase x) y off adj
  apply cut.trans
  apply card_le_card_of_injOn Prod.fst
  · intro e k
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨(edge e k).1.1,
      mem_of_mem_erase (mem_sdiff.mp (mem_cutEdges.mp k).1).1⟩,(edge e k).1⟩
  intro e k t l eq
  obtain ⟨_,b,adj⟩ := mem_cutEdges.mp l
  obtain ⟨q,n⟩ := mem_sdiff.mp b
  exact Prod.ext eq ((edge e k).2 _ (mem_inter.mp q).2 n
    (by rw [show e.1 = t.1 from eq]; exact g.wit.edges adj))

#print axioms ReturnOn.two_outlets
end ThreeEdges.Support.Policy.Offer
