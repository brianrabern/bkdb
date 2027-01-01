import ExactRow

/-! # The obstruction lies on one clique of at most eight names -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.V3.Partition Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t : Sides V} {b : Bool} {K : Holds V}
    {C D A B Q R W T : Finset V} {v w x y z i : V}
    {J : SimpleGraph V} [DecidableRel J.Adj]

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) s)

include sel in
theorem ArcCore.same (a : P.ArcCore G r K s b x y D) :
    P.records G r y = P.records G r x := by
  obtain ⟨t,_,_,W,o,h,_,step⟩ := a.2.2.2.2.2
  subst x
  obtain ⟨_,_,_,_,_,_,_,next⟩ := step.1
  have now : (P.chosen G r).current K (exchange t b o.high y) := next
  exact funext (same_visit sel.best o.ready.domain.cur.1.1 (o.ready.here o.hrow)
    (o.ready.away o.spare) now.1.1)

include m sel in
theorem ArcCore.adjacent (a : P.ArcCore G r K s b x y D)
    (same : P.records G r z = P.records G r x) (ne : x ≠ z) : G.Adj x z := by
  obtain ⟨t,_,_,W,o,h,_,_⟩ := a.2.2.2.2.2
  subst x
  have d := o.ready.domain
  have mem := mem_union_left o.pool o.hrow
  have k : P.has G r (!b) o.label ∧ o.high ∈ o.label := by
    rcases d.roster with ⟨_,c⟩ | ⟨_,_,f,g⟩
    · exact name_spec (c _ mem)
    exact ⟨f,(g _ mem).2.2⟩
  have eq : P.key G r (!b) z = P.key G r (!b) o.high := congrFun same (!b)
  exact (d.support sel m mem).2.1 z (mem_key.mp (eq.ge (mem_key.mpr k))).2 ne.symm

include m sel sink

/-- All occurrences of this core agree on the membership of every
vertex with the same records, even those not used to form the offer. -/
theorem ArcCore.fixes (a : P.ArcCore G r K s b x y D)
    (same : P.records G r z = P.records G r x)
    (p : ReflTransGen (P.Move G r K b) s t) (d : CoreAt G t b D)
    {u : Sides V} (q : ReflTransGen (P.Move G r K b) s u) (c : CoreAt G u b D) :
    z ∈ t b ↔ z ∈ u b := by
  obtain ⟨l,path,_,W,o,h,part,_⟩ := a.2.2.2.2.2
  subst x
  subst D
  have sl := sink_again sink path
  have eq := (o.exact_row m sel sl ((sink _ path).trans p) d).trans
    (o.exact_row m sel sl ((sink _ path).trans q) c).symm
  simpa only [mem_filter,same,and_true] using Finset.ext_iff.mp eq z

/-- The finite family contains a directed cycle since every name
has a successor. All the names are in one clique and share records. -/
theorem one_row_cycle
    (supply : ∀ t, ReflTransGen (P.Move G r K b) s t →
      ∃ i W, Nonempty (P.Offer G r K t b i W) ∧ CoreAt G t b (W ∩ fixed G t b)) :
    ∃ Q : Finset V, 2 ≤ Q.card ∧ Q.card ≤ 8 ∧ CliqueOn G Q ∧
      (∀ x ∈ Q, ∀ y ∈ Q, P.records G r x = P.records G r y) ∧
      ∀ x ∈ Q, ∃ y ∈ Q, ∃ D, P.ArcCore G r K s b x y D := by
  classical
  obtain ⟨U,⟨i,k⟩,next⟩ := spare_cycle m sel sink supply
  let Q := U.filter fun y => P.records G r y = P.records G r i
  have step (x) (h : x ∈ Q) : ∃ y ∈ Q, ∃ D, P.ArcCore G r K s b x y D := by
    obtain ⟨u,e⟩ := mem_filter.mp h
    obtain ⟨y,l,D,d⟩ := next x u
    exact ⟨y,mem_filter.mpr ⟨l,(d.same sel).trans e⟩,D,d⟩
  have same (x) (h : x ∈ Q) (y) (l : y ∈ Q) : P.records G r x = P.records G r y :=
    (mem_filter.mp h).2.trans (mem_filter.mp l).2.symm
  have cl : CliqueOn G Q := by
    intro x h y l ne
    obtain ⟨_,_,_,a⟩ := step x h
    exact a.adjacent m sel (same y l x h) ne
  have iq : i ∈ Q := mem_filter.mpr ⟨k,rfl⟩
  obtain ⟨j,l,_,a⟩ := step i iq
  refine ⟨Q,one_lt_card.mpr ⟨i,iq,j,l,a.1.ne⟩,?_,cl,same,step⟩
  by_contra! big
  obtain ⟨T,sub,n⟩ := exists_subset_card_eq (show 9 ≤ Q.card by omega)
  exact m.cliqueFree T ⟨fun _ h _ k ne => cl _ (sub h) _ (sub k) ne,n⟩

#print axioms ArcCore.fixes
#print axioms one_row_cycle
end ThreeEdges.Support.Policy
