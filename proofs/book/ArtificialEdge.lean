import SinkProjection
import FourReturn

/-! # Can a shuffle realise the added edge?

A lift of a small critical graph is allowed to identify vertices. A
new fixed vertex means one absent from every witness at the reference
position, not a vertex which has just changed its release status. -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition Relation TwoExits
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t : Sides V} {b : Bool}
    {u w z v a : V} {K : Holds V} {T S B U W : Finset V}
    {F J : SimpleGraph V} {p : V → V}

/-- In particular, one cannot win by allowing extra releases in the
realisation. They need not even occur in a witness at the old position. -/
theorem Projection.realise (q : Projection G s t b p)
    (crit : CriticalOn F U) (g : V → V) (sub : U.image g ⊆ t b)
    (edges : ∀ i ∈ U, ∀ j ∈ U, F.Adj i j → G.Adj (g i) (g j)) :
    (∃ I X, Witness G (s b) I X ∧ X ⊆ (U.image g).image p ∧ X.card ≤ U.card) ∨
    (∃ y ∈ U.image g, y ∈ fixed G s b ∧ ¬ Seen G (s b) y) := by
  classical
  by_cases fresh : ∃ y ∈ U.image g, y ∈ fixed G s b ∧ ¬ Seen G (s b) y
  · exact .inr fresh
  have bad : ¬ ColOn G (U.image g) 4 := by
    rintro ⟨c,h,k⟩
    exact crit.bad ⟨c ∘ g,fun _ hi => h _ (mem_image_of_mem g hi),
      fun i hi j hj e => k _ (mem_image_of_mem g hi) _ (mem_image_of_mem g hj)
        (edges _ hi _ hj e)⟩
  obtain ⟨Y,hY,H,le,c,_⟩ := exists_criticalOn bad
  have f : Witness G (t b) H Y := ⟨hY.trans sub,le,c⟩
  obtain ⟨I,X,i,inc,n,_⟩ := q.pull f (fun y k fy => by
    by_contra no
    exact fresh ⟨y,hY k,q.same.le fy,no⟩)
  exact .inl ⟨I,X,i,inc.trans (image_mono p hY),n.trans ((card_le_card hY).trans card_image_le)⟩

variable [DecidableRel J.Adj] (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) s) (path : ReflTransGen (P.Move G r K b) s t)
include m sel sink path

/-- If a smaller witness appears anywhere in this sink, it contains a
fixed vertex that occurs in no witness at the starting position. -/
theorem smaller_needs_new_fixed (f : Witness G (t b) F U)
    (small : ∀ I X, Witness G (s b) I X → U.card < X.card) :
    ∃ y ∈ U, y ∈ fixed G s b ∧ ¬ Seen G (s b) y := by
  classical
  obtain ⟨p,q⟩ := sink_projection m sel sink path
  by_contra no
  obtain ⟨I,X,i,_,n,_⟩ := q.pull f (fun y k fy => by
    by_contra miss
    exact no ⟨y,k,q.same.le fy,miss⟩)
  exact (small I X i).not_ge n

/-- The pair core is strictly smaller even than the original departing
witness when w saw at most three vertices of its remainder. -/
theorem artificial_descent {x : V} {L : SimpleGraph V} [DecidableRel L.Adj]
    (j : Witness G (s b) L W) (xw : x ∈ W) (hi : 5 ≤ degIn L W x)
    (h : Triple J T S B w u z v a) (d : PairCore J F S U w u)
    (shore : S ⊆ W.erase x)
    (tr : P.Trial G r K s b x w) (f : Witness G (exchange s b x w b) J T)
    (g : V → V) (sub : U.image g ⊆ t b)
    (edges : ∀ i ∈ U, ∀ k ∈ U, F.Adj i k → G.Adj (g i) (g k)) :
    (∃ I X, Witness G (s b) I X ∧ X.card + 2 ≤ W.card) ∨
    (∃ y ∈ U.image g, y ∈ fixed G s b ∧ ¬ Seen G (s b) y ∧ y ∉ W) := by
  classical
  have back (i) (si : i ∈ S) (xi : L.Adj x i) : J.Adj w i := by
    have it := h.st (mem_insert_of_mem si)
    have wi := (tr.reverse m).sees m sel f it (fun e => h.ws (e ▸ si)) (j.edges xi)
    exact high_edge m tr.next f ⟨h.wt,h.high⟩ (f.sub it) wi
  have upper : degIn L S x ≤ 3 := by
    rw [← h.side.three]
    exact card_le_card fun i k => mem_anchors.mpr
      ⟨(mem_anchors.mp k).1,back i (mem_anchors.mp k).1 (mem_anchors.mp k).2⟩
  have cut : degIn L W x = degIn L S x + degIn L (W.erase x \ S) x := by
    rw [← degIn_union disjoint_sdiff,union_sdiff_of_subset shore]
    have eq := add_degree (J := L) (x := x) (notMem_erase x W)
    rw [insert_erase xw] at eq
    simpa using eq
  have rest : degIn L (W.erase x \ S) x ≤ (W.erase x \ S).card :=
    card_le_card (filter_subset ..)
  have room := card_sdiff_add_card_eq_card shore
  rw [card_erase_of_mem xw] at room
  have sz := (card_le_card d.sub).trans (card_insert_le ..)
  obtain ⟨p,q⟩ := sink_projection m sel sink path
  rcases q.realise d.crit g sub edges with ⟨I,X,i,_,n⟩ | ⟨y,k,fy,no⟩
  · exact .inl ⟨I,X,i,by omega⟩
  exact .inr ⟨y,k,fy,no,fun yw => no ⟨L,W,j,yw⟩⟩

/-- Even the two ends of the artificial edge cannot be joined by
rearranging the occupants. Here s is the returning position. -/
theorem artificial_missing (cur : (P.chosen G r).current K s)
    (j : Witness G (s b) J T) (h : Triple J T S B w u z v a) :
    ∃ p, Projection G s t b p ∧
      ∀ i ∈ t b, ∀ k ∈ t b, p i = w → p k = u → ¬ G.Adj i k := by
  classical
  obtain ⟨p,q⟩ := sink_projection m sel sink path
  have ut := h.st (mem_insert_of_mem h.us)
  have old {i} (it : i ∈ t b) (hi : p i ∈ T) (fi : i ∈ fixed G t b) : Seen G (s b) i := by
    rw [q.pins _ it (mem_filter.mp (q.same.le fi)).1] at hi
    exact ⟨J,T,j,hi⟩
  refine ⟨p,q,?_⟩
  intro i it k kt ei ek e
  have hit := q.edge i it (old it (ei.symm ▸ h.wt)) k kt (old kt (ek.symm ▸ ut)) e
  rw [ei,ek] at hit
  exact h.missing (high_edge m cur j ⟨h.wt,h.high⟩ (j.sub ut) hit)

#print axioms artificial_missing
#print axioms artificial_descent
#print axioms smaller_needs_new_fixed
end ThreeEdges.Support.Policy
