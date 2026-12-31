import UnseenFamily
import HoleFork

/-! # All the distinct spares at a minimum, without an erasure -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.V3.Partition Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t : Sides V} {b : Bool} {K : Holds V}
    {C D A B Q R W T : Finset V} {v w x y z i : V}
    {J : SimpleGraph V} [DecidableRel J.Adj]

/-- One spare may be offered more than once, with different supports
or different departing highs. Count the vertex just once. -/
def Offered (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : Sides V) (K : Holds V) (s : Sides V) (b : Bool) (i : V) :=
  ∃ W, MinimalBad G W ∧ Nonempty (P.Offer G r K s b i W)

noncomputable def allOffers (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : Sides V) (K : Holds V) (s : Sides V) (b : Bool) :=
  univ.filter (P.Offered G r K s b)

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) s) (o : P.Offer G r K s b i W)
include m sel sink o

theorem Offer.private_unseen (fix : z ∈ fixed G s b \ W) (e : G.Adj i z)
    (p : ReflTransGen (P.Move G r K b) s t) (away : i ∉ t b) : ¬ Seen G (t b) z := by
  rintro ⟨F,Y,f,k⟩
  obtain ⟨A,c,l⟩ := component_exists G (mem_sdiff.mp fix).1
  exact disjoint_left.mp (o.absent m sel sink c.sub c.conn l (mem_sdiff.mp fix).2 e
    p away f) l k

omit [DecidableRel J.Adj] in
theorem Offer.both (j : Witness G (o.afterSwap i b) J T) (it : i ∈ T) :
    (∃ v ∈ T.erase i, v ∈ W) ∧
    (∃ z ∈ T.erase i, z ∈ fixed G s b \ W ∧ G.Adj i z) := by
  have rest : T.erase i ⊆ (s b).erase o.high := by
    intro v l
    have h := j.sub (mem_of_mem_erase l)
    simp only [Offer.afterSwap,exchange,↓reduceIte] at h
    exact (mem_insert.mp h).resolve_left (mem_erase.mp l).1
  have four : 4 ≤ degIn G (T.erase i) i := by
    apply (j.lower it).trans
    apply card_le_card
    intro v h
    obtain ⟨k,a⟩ := mem_anchors.mp h
    exact mem_anchors.mpr ⟨mem_erase.mpr ⟨a.ne.symm,k⟩,a⟩
  exact o.four_hits m sel sink le_rfl rest four

omit [DecidableRel J.Adj] in
theorem Offer.entry_at {H : V → Prop} (base : Base G (s b) H)
    (has : ∀ v ∈ W, H v) (j : Witness G (o.afterSwap i b) J T) (it : i ∈ T)
    (zt : z ∈ T) (fix : z ∈ fixed G s b \ W) (e : G.Adj i z) (zc : z ∈ C) :
    P.Entry G r K s b H C i (o.afterSwap i) J T := by
  obtain ⟨v,l,k⟩ := (o.both m sel sink j it).1
  refine ⟨o.ready.domain.cur,.single (o.choose_spare m sel o.spare),(o.move_data m sel).2,
    base,?_,?_,j,it,o.away,⟨v,mem_of_mem_erase l,has _ k⟩,
    ⟨z,zc,zt,fun _ p h => o.private_unseen m sel sink fix e p h⟩⟩
  · intro v h
    obtain ⟨vs,n⟩ := mem_filter.mp h
    have ne : v ≠ o.high := fun eq => n (eq.symm ▸ has _ o.first.1)
    simp [Offer.afterSwap,exchange,vs,ne]
  simp only [Offer.afterSwap,exchange,↓reduceIte]
  exact insert_subset (mem_insert_self ..) ((erase_subset ..).trans (subset_insert ..))

omit [DecidableRel J.Adj] in
theorem Offer.entry (j : Witness G (o.afterSwap i b) J T) (it : i ∈ T) :
    P.Entry G r K s b (Seen G (s b)) (unseen G (s b)) i (o.afterSwap i) J T := by
  obtain ⟨z,l,k,e⟩ := (o.both m sel sink j it).2
  refine o.entry_at m sel sink ?_ (fun _ h => ⟨o.graph,W,o.j,h⟩) j it
    (mem_of_mem_erase l) k e (mem_filter.mpr
      ⟨(mem_filter.mp (mem_sdiff.mp k).1).1,o.private_unseen m sel sink k e .refl o.away⟩)
  rintro v ⟨F,A,f,h⟩
  exact ⟨F,A,f,h,fun _ y => ⟨F,A,f,y⟩⟩

omit [DecidableRel J.Adj] in
theorem Offer.single_entry (j : Witness G (o.afterSwap i b) J T) (it : i ∈ T) :
    P.Entry G r K s b (· ∈ W) (s b \ W) i (o.afterSwap i) J T := by
  obtain ⟨z,l,k,e⟩ := (o.both m sel sink j it).2
  exact o.entry_at m sel sink (fun _ h => ⟨o.graph,W,o.j,h,fun _ y => y⟩)
    (fun _ h => h) j it (mem_of_mem_erase l) k e
    (mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp k).1).1,(mem_sdiff.mp k).2⟩)

omit o
include m sel sink
variable (least : P.LeastSupports G r K s b)
include least

theorem Offered.demand (h : P.Offered G r K s b i) :
    P.Demand G r K s b (unseen G (s b)) i 2 := by
  classical
  obtain ⟨W,bad,⟨o⟩⟩ := h
  obtain ⟨J,d,T,j,_,it,_⟩ := o.immediate m sel least bad
  exact ⟨_,J,d,T,o.entry m sel sink j it,.inl le_rfl⟩

/-- Every row spends from the same set of releases. No choice of
blank, separator or particular initial witness occurs in the bound. -/
theorem offers_bound :
    2 * (P.allOffers G r K s b).card ≤ (bank G s b (unseen G (s b))).card := by
  have a : Region G (s b) (Seen G (s b)) (unseen G (s b)) := ⟨Subset.rfl,fun _ _ _ k _ => k⟩
  have h := family_budget (Q := P.allOffers G r K s b) m sel sink a (fun _ => 2)
    (fun _ k => Offered.demand m sel sink least (mem_filter.mp k).2)
  simpa [mul_comm] using h

#print axioms Offer.entry
#print axioms offers_bound
end ThreeEdges.Support.Policy
