import PrivateContact

/-! # The common graph can be recoloured freely before choosing the occupant -/
namespace ThreeEdges.Support.Policy.Offer
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition BK9.V3.Static Palette Relation
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {K : Holds V} {Y W D A B : Finset V} {w i j z u : V}
    {o : P.Offer G r K s b w W} {c : V → ℕ}

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (p : P.BestPaint G r K s b Y) (blank : o.high ∈ s b \ Y)
namespace Test
variable (h : o.Test Y i D)
include m sel p h

theorem disjoint (g : o.Test Y j A) (ne : i ≠ j) : Disjoint D A := by
  apply Finset.disjoint_left.mpr
  intro v vd va
  exact ne (o.unique_full (h.full m sel p vd) h.option (g.full m sel p va) g.option
    (h.parts vd).1 (h.parts vd).2.2)

theorem no_edge (g : o.Test Y j A) (ne : i ≠ j) (zd : z ∈ D) (ua : u ∈ A) :
    ¬ G.Adj z u := by
  obtain ⟨_,k,zc⟩ := component_exists G (h.parts zd).2.1
  exact fun e => h.separate m sel p g ne k zd zc ua (k.closed _ zc _ (g.parts ua).2.1 e)

include blank
/-- If another test uses the same boundary release then it has
only one edge there, including all other rival tests together. -/
theorem one_other (g : o.Test Y j A) (ne : i ≠ j)
    (zd : z ∈ D) (k : u ∈ o.outside Y) (e : G.Adj z u)
    (a : V) (ha : a ∈ A) (ea : G.Adj u a) :
    anchors G (Y \ (o.outside Y ∪ D)) u = {a} := by
  have inA := g.parts ha
  have off := Finset.disjoint_right.mp (h.disjoint m sel p g ne) ha
  have member : a ∈ anchors G (Y \ (o.outside Y ∪ D)) u :=
    mem_anchors.mpr ⟨mem_sdiff.mpr ⟨inA.1,fun b =>
      (mem_union.mp b).elim inA.2.2 off⟩,ea⟩
  exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr member)
    ((h.spare_edge m sel p blank zd k e).trans (card_singleton a).ge)).symm

/-- Every candidate can be tried after *any* recolouring of the common
graph. For every trial and every pairing, some whole components have
no singleton hit. -/
theorem obstruction (pc : Paint G (o.outside Y) 4 c) (q : Pairing) :
    (available G (o.outside Y) 4 i c).Nonempty ∧
    ∀ a ∈ available G (o.outside Y) 4 i c,
      ∃ A ⊆ D, Closed G D A ∧ 0 < degIn G A i ∧
        ¬ Extends G 4 (insert i (o.outside Y)) A (q.allows (Function.update c i a)) ∧
        ∀ B, q.Free G (insert i (o.outside Y)) (Function.update c i a) B →
          (cutEdges G A B).card ≠ 1 := by
  have three := o.three m sel p blank h.option
  have le : 4 ≤ (available G (o.outside Y) 4 i c).card + degIn G (o.outside Y) i := slots
  refine ⟨card_pos.mp (by omega),?_⟩
  intro a ha
  have no : i ∉ o.outside Y := fun h' =>
    (o.option_data m sel p blank h.option).2.2.1 (o.outside_sub h')
  have free (v) (hv : v ∈ o.outside Y) (e : G.Adj i v) : c v ≠ a :=
    fun eq => (mem_sdiff.mp ha).2 (mem_image.mpr ⟨v,mem_anchors.mpr ⟨hv,e⟩,eq⟩)
  have add : Paint G (insert i (o.outside Y)) 4 (Function.update c i a) := by
    constructor
    · intro u hu
      by_cases eq : u = i
      · subst u; simpa using mem_range.mp (mem_sdiff.mp ha).1
      simpa [eq] using pc.1 u ((mem_insert.mp hu).resolve_left eq)
    intro u hu v hv e
    rcases mem_insert.mp hu with rfl|k
    · simpa [e.ne.symm] using (free v ((mem_insert.mp hv).resolve_left e.ne.symm) e).symm
    have n : u ≠ i := fun eq => no (eq ▸ k)
    rcases mem_insert.mp hv with rfl|l
    · simpa [n] using free u k e.symm
    have t : v ≠ i := fun eq => no (eq ▸ l)
    simpa [t,n] using pc.2 u k v l e
  rcases q.repair add h.apart (fun z k => (h.degree m sel p blank k).le) with
    ⟨f,paint,_⟩ | ⟨A,s,n,bad,cl,stable⟩
  · exact (h.bad ⟨f,paint⟩).elim
  exact ⟨A,s,cl,h.contact m sel p blank s n cl,bad,stable⟩
end Test

include m sel p blank
/-- Pick one test per option. Before inserting any option, *every*
colouring of the common graph extends over all the tests simultaneously. -/
theorem restore_tests (d : V → Finset V) (hd : ∀ i ∈ o.options, o.Test Y i (d i))
    (pc : Paint G (o.outside Y) 4 c) :
    Extends G 4 (o.outside Y) (o.options.biUnion d) (fun v a => a = c v) := by
  let E := o.outside Y
  let L := o.options.biUnion d
  have dis : Disjoint E L := by
    apply Finset.disjoint_right.mpr
    intro z hz
    obtain ⟨i,hi,zi⟩ := mem_biUnion.mp hz
    exact ((hd i hi).parts zi).2.2
  have short (i) (hi : i ∈ o.options) (z) (zi : z ∈ d i) :
      degIn G (E ∪ L) z + (if G.Adj z i then 1 else 0) ≤ 4 := by
    have sub : anchors G (E ∪ L) z ⊆ anchors G (E ∪ d i) z := by
      intro v k
      obtain ⟨h,e⟩ := mem_anchors.mp k
      refine mem_anchors.mpr ⟨?_,e⟩
      rcases mem_union.mp h with a|a
      · exact mem_union_left _ a
      obtain ⟨j,hj,vj⟩ := mem_biUnion.mp a
      have eq : i = j := by_contra (fun n => (hd i hi).no_edge m sel p (hd j hj) n zi vj e)
      subst j
      exact mem_union_right _ vj
    have deg := (hd i hi).degree m sel p blank zi
    have no := (o.option_data m sel p blank hi).2.2.1
    have out : i ∉ o.outside Y ∪ d i := fun h => no ((mem_union.mp h).elim
      (fun k => o.outside_sub k) (fun k => ((hd i hi).parts k).1))
    rw [insert_union,K6Free.degIn_insert_of_notMem out] at deg
    exact (Nat.add_le_add (card_le_card sub) le_rfl).trans deg.le
  have cap (z) (k : z ∈ L) : degIn G (E ∪ L) z ≤ 4 := by
    obtain ⟨i,hi,zi⟩ := mem_biUnion.mp k
    exact (Nat.le_add_right ..).trans (short i hi z zi)
  by_contra bad
  have start : Extends G 4 E ∅ (fun v a => a = c v) := ⟨c,by simpa [E] using pc,fun _ _ => rfl⟩
  obtain ⟨A,s,n,_,cl,_,tight⟩ := stalled start bad dis cap
  obtain ⟨z,za⟩ := n
  obtain ⟨i,hi,zi⟩ := mem_biUnion.mp (s za)
  have part : Closed G (d i) (A ∩ d i) := by
    intro u h v k e
    exact mem_inter.mpr ⟨cl _ (mem_inter.mp h).1 _ (mem_biUnion.mpr ⟨i,hi,k⟩) e,k⟩
  have hit := (hd i hi).contact m sel p blank inter_subset_right ⟨z,mem_inter.mpr ⟨za,zi⟩⟩ part
  obtain ⟨v,hv,e⟩ := degIn_pos_iff.mp hit
  have le := short i hi _ (mem_inter.mp hv).2
  rw [ite_eq_left e.symm,tight _ (mem_inter.mp hv).1] at le
  omega

#print axioms restore_tests
#print axioms Test.obstruction
#print axioms Test.one_other
end ThreeEdges.Support.Policy.Offer
