import SameLow

/-! # No candidate can serve both fixed rows of the different-low pattern -/

namespace BK9.V3.Slots.MarkedSide
open Finset SimpleGraph HighLabels BK9.V3.Partition Displays.WitnessPlacement
open scoped Classical
variable {A N V : Type*} [DecidableEq V] [Fintype V]
    {F : Restriction A N V} {G J I : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel J.Adj]
    {s t : A} {S U T W R : Finset V} {P Q : Finset (Finset V)}
    {p y x z a b c d g : V} {X Z D : N} {M : MovingFamily G F}
    (f : MarkedSide M s J S P U T p y x z a b c X Z)
    (az : a ∈ F.family.pool Z) (e : LaterComparisons M) (test : LabelTests M)
    (xb : J.Adj x b) (zc : J.Adj z c)
include f

theorem b_hit (xb : J.Adj x b) : ∀ n, b ∉ F.family.pool n := by
  intro k bk
  have eq := (M.positions f.occurs).same f.shape.dx (mem_filter.mp f.shape.swap.a_low).1
    xb f.left.2 bk
  exact f.diff (eq.trans (f.swap.member_a bk).symm)

include az e test xb zc
theorem different_extras [DecidableRel I.Adj] (occ : M.occurs t I W Q)
    (pair : LowTriangle I W R a d) :
    ∃ g, (∀ k, g ∉ F.family.pool k) ∧ WitnessExtraContact G (F.H s) J S b g ∧
      WitnessExtraContact G (F.H s) J S c g := by
  obtain ⟨br,cr⟩ := f.pair_rows az occ pair e.toEndPlacement test
  obtain ⟨g,gr,out⟩ := exists_mem_notMem_of_card_lt_card
    (show ({b,c} : Finset V).card < R.card by rw [card_pair f.shape.bc,pair.size]; decide)
  simp only [mem_insert,mem_singleton,not_or] at out
  obtain ⟨sub,fix⟩ := M.pair_fixed occ pair s
  have gh := (mem_anchors.mp (sub gr)).1
  have gp : g ≠ p := fun eq => Finset.disjoint_left.mp (f.outside_label az occ pair test)
    (mem_insert_self ..) (eq ▸ gr)
  have no {n w} (wn : w ∈ F.family.pool n) : g ≠ w :=
    fun eq => fix _ gr n (eq.symm ▸ wn)
  have o := (M.inputs occ).witness
  have bg := o.edges (pair.clique _ br _ gr (Ne.symm out.1))
  have cg := o.edges (pair.clique _ cr _ gr (Ne.symm out.2))
  refine ⟨g,fix _ gr,⟨gh,bg,?_,.inr ⟨c,mem_erase.mpr ⟨f.shape.bc.symm,
    (mem_filter.mp f.shape.c_low).1⟩,cg.symm⟩⟩,gh,cg,?_,.inr ⟨b,mem_erase.mpr
    ⟨f.shape.bc,(mem_filter.mp f.shape.swap.a_low).1⟩,bg.symm⟩⟩
  · rw [f.shape.swap.a_contacts f.shape.dx.1 f.shape.xp xb]
    simp [gp,no az,out,no (show x ∈ F.family.pool X from f.left.2)]
  · rw [f.shape.c_contacts f.shape.dz.1 f.shape.right.symm zc]
    simp [no az,out,no (show y ∈ F.family.pool X from f.mate.2),
      no (show z ∈ F.family.pool Z from f.right.2)]

theorem no_different [DecidableRel I.Adj] (occ : M.occurs t I W Q)
    (pair : LowTriangle I W R a d) (dd : d ∈ F.family.pool D)
    (uniq : M.PartnerUnique) : False := by
  obtain ⟨g,fix,bg,cg⟩ := f.different_extras az e test xb zc occ pair
  obtain ⟨br,cr⟩ := f.pair_rows az occ pair e.toEndPlacement test
  have w := (M.inputs f.occurs).witness
  have o := (M.inputs occ).witness
  obtain ⟨B,mn⟩ := M.primary s
  obtain ⟨gb,eb⟩ := w.spare mn (M.bound _) (mem_filter.mp f.shape.swap.a_low).1 bg
  obtain ⟨gc,ec⟩ := w.spare mn (M.bound _) (mem_filter.mp f.shape.c_low).1 cg
  rw [f.shape.swap.a_contacts f.shape.dx.1 f.shape.xp xb] at eb
  rw [f.shape.c_contacts f.shape.dz.1 f.shape.right.symm zc] at ec
  have bd := o.edges (pair.second _ br).symm
  have cd := o.edges (pair.second _ cr).symm
  have ad : a ∉ F.family.pool D := by
    intro mem
    exact (M.apart (show M.pair t a d from ⟨I,_,W,Q,R,occ,pair⟩)).2
      (M.nodes.clique D mem dd pair.ne)
  have bf := f.b_hit xb
  have cf := f.c_fixed e.separate az
  have must {i} (id' : i ∈ F.family.pool D) (ih : i ∈ F.H s)
      (bi : G.Adj b i) : i = x := by
    have hit : i ∈ anchors G (F.H s) b := mem_anchors.mpr ⟨ih,bi⟩
    rw [eb] at hit
    simp only [mem_insert,mem_singleton] at hit
    rcases hit with rfl | rfl | rfl | rfl | eq
    · exact (fix D id').elim
    · exact (f.protected_fixed D id').elim
    · exact (ad id').elim
    · exact (cf D id').elim
    · exact eq
  have no : d ∉ F.H s := by
    intro dh
    have eq := must dd dh bd
    subst d
    have eq := uniq X x f.left.2 s t z a f.pair
      (show M.pair t x a from ⟨I,_,W,Q,R,occ,pair.swap⟩)
    exact f.shape.right_ne eq.symm
  have ch := w.sub (mem_filter.mp f.shape.c_low).1
  have bcarr := e.opposite_at f.swap.ah bf gb dd no bd (.terminal occ pair br az dd)
  have ccarr := e.opposite_at ch cf gc dd no cd (.terminal occ pair cr az dd)
  obtain ⟨i,io⟩ := MovingFamily.occupied_nonempty F s D
  have eq := must (F.family.within s D io) (mem_inter.mp io).2 (e.member io f.swap.ah bcarr bf)
  subst i
  have hit : x ∈ anchors G (F.H s) c := mem_anchors.mpr
    ⟨(mem_inter.mp io).2,e.member io ch ccarr cf⟩
  rw [ec] at hit
  simp only [mem_insert,mem_singleton] at hit
  exact hit.elim (fun h => fix X (h ▸ f.left.2)) fun k =>
    k.elim f.shape.left.ne fun l => l.elim f.shape.left_ne.symm fun m =>
      m.elim f.shape.swap.left_ne.symm f.shape.old.ne

end BK9.V3.Slots.MarkedSide
