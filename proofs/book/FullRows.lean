import BoardMoves

/-! # A full row stays full by counting four opposite places -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {x y w z : V} {R Q D E : Finset V}
open BK9.V3
variable {J : SimpleGraph V} [DecidableRel J.Adj] {W X Y C T : Finset V}
    {K : Holds V} {u v : V}

open Relation
variable {t : Sides V} {A B : Finset V}

noncomputable def occupantsHere (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Sides V) (b : Bool) (D : Finset V) := (D ∩ s b) \ fixed G s b

theorem Selected.read_group (sel : P.Selected G r K) (m : Reverse.Minimum G)
    (cur : (P.chosen G r).current K s) (rx : Release G (s b) x)
    (id : D = carrier G (anchors G (s (!b)) x)) :
    releaseGroup G (s b) x = occupantsHere G s b D := by
  classical
  subst D
  ext v
  constructor
  · intro h
    obtain ⟨vs,rv,e⟩ := mem_filter.mp h
    refine mem_sdiff.mpr ⟨mem_inter.mpr ⟨?_,vs⟩,fun k => (mem_filter.mp k).2 rv⟩
    rcases e with rfl | e
    · exact mem_carrier.mpr (.inr fun _ k => (mem_anchors.mp k).2)
    rw [sel.separated.common s cur b x v rx rv e]
    exact mem_carrier.mpr (.inr fun _ k => (mem_anchors.mp k).2)
  intro h
  obtain ⟨k,no⟩ := mem_sdiff.mp h
  obtain ⟨vd,vs⟩ := mem_inter.mp k
  exact mem_filter.mpr ⟨vs,Classical.byContradiction fun bad => no (mem_filter.mpr ⟨vs,bad⟩),
    or_iff_not_imp_left.mpr (release_sees m sel cur.1.1 rx v vd)⟩

theorem count_here (c : Complete G s) (has : P.has G s (!b) D) :
    (occupantsHere G s b D).card + (D ∩ fixed G s b).card + 4 = D.card := by
  classical
  have four := (has.occupants (c b).1.right).1.four.card_eq
  have part : D ∩ s b ∪ D ∩ s (!b) = D := by
    ext v
    simp only [mem_union,mem_inter]
    have := (c b).2 v
    tauto
  have dis : Disjoint (D ∩ s b) (D ∩ s (!b)) :=
    (c b).1.disj.mono inter_subset_right inter_subset_right
  have le := card_union_of_disjoint dis
  rw [part,four] at le
  have eq : (D ∩ s b) ∩ fixed G s b = D ∩ fixed G s b := by
    ext v
    simp only [mem_inter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,(mem_filter.mp h.2).1⟩,h.2⟩⟩
  unfold occupantsHere
  rw [← eq,card_sdiff_add_card_inter,le]

theorem Ready.subset_here (a : P.Ready G r K s b R D T)
    (m : Reverse.Minimum G) (sel : P.Selected G r K) :
    R ⊆ occupantsHere G s b D := by
  classical
  intro v h
  have k := mem_union_left T h
  exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨(a.domain.support sel m k).1,a.here h⟩,
    fun f => (mem_filter.mp f).2 (a.domain.release _ k (a.here h))⟩

/-- No comparison of the intervening moves is necessary. The carrier
has four opposite occupants throughout, and fixed vertices cannot change. -/
theorem Ready.full_row (a : P.Ready G r K s b R D T)
    (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (same : fixed G t b = fixed G s b) (old : R = occupantsHere G s b D)
    (now : P.Ready G r K t b A D B) (size : A.card = R.card) :
    A = occupantsHere G t b D := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by rw [← now.size]; omega)
  have req : P.has G r (!b) D := by
    rcases now.domain.roster with ⟨_,n⟩ | ⟨_,_,d,_⟩
    · exact (name_spec (n x (mem_union_left _ hx))).1
    exact d
  have count {z} (c : P.With G r z) :=
    count_here c.1 (With.transfer ⟨sel.best.1,rfl⟩ c req)
  have before := count a.domain.cur.1.1
  have after := count now.domain.cur.1.1
  rw [same] at after
  apply eq_of_subset_of_card_le (now.subset_here m sel)
  rw [size,old]
  omega

theorem Ready.full (a : P.Ready G r K s b R D T)
    (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) s) (path : ReflTransGen (P.Move G r K b) s t)
    (old : R = occupantsHere G s b D)
    (now : P.Ready G r K t b A D B) (size : A.card = R.card) (hx : x ∈ A) :
    A = releaseGroup G (t b) x := by
  have h := mem_union_left B hx
  rw [sel.read_group m now.domain.cur (now.domain.release _ h (now.here hx))
    ((now.domain.support sel m h).2.2 (now.here hx))]
  exact a.full_row m sel (fixed_eq m sel sink path) old now size

#print axioms Selected.read_group
#print axioms Ready.full
end ThreeEdges.Support.Policy
