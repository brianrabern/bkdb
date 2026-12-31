import FourNeighbours
import CommonOutside
import FirstContact

/-! # Two different spares cannot both be cut off in their private fixed regions -/
namespace ThreeEdges.Support.Policy.Offer
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.V3.Partition Relation
open ThreeEdges.Boundary.Links
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool} {K : Holds V}
    {Y W D A C : Finset V} {w i j z : V}

variable (o : P.Offer G r K s b w W) (m : Reverse.Minimum G)
    (sel : P.Selected G r K) (p : P.BestPaint G r K s b Y)
    (blank : o.high ∈ s b \ Y)

include m sel p blank

theorem spare_candidate (hi : i ∈ o.pool) (avoid : ∀ z ∈ D, ¬G.Adj i z) :
    candidate P G r K s b Y D i := by
  have l : i ∈ o.options := mem_insert_of_mem hi
  obtain ⟨_,sub,out,_⟩ := o.option_data m sel p blank l
  exact ⟨_,o.path m sel l,(subset_insert ..).trans sub,
    mem_sdiff.mpr ⟨sub (mem_insert_self ..),out⟩,avoid⟩

/-- Two exterior contacts and the stationary row give the two degree
bounds even if we have not assumed the old remainder is coloured. -/
theorem private_divide (hi : i ∈ o.pool) (sub : A ⊆ Y \ D)
    (out : A ⊆ fixed G s b \ W) (two : 2 ≤ degIn G A i)
    (sep : ∀ y ∈ A, ∀ z ∈ (Y \ D) \ A, ¬G.Adj y z) :
    Divide G (Y \ D) i A := by
  let q := o.sibling i hi
  obtain ⟨d,next⟩ := q.move_data m sel
  have stay := q.two_stay m sel d
  let X := o.afterSwap i b
  have yx : Y ⊆ X := by
    simp only [X,afterSwap,exchange,↓reduceIte]
    exact fun v h => mem_insert_of_mem (mem_erase.mpr
      ⟨fun e => (mem_sdiff.mp blank).2 (e ▸ h),p.sub h⟩)
  have rel := (d.enters m next).1
  have five : degIn G X i = 5 :=
    ((next.1.1.1 b).1.opposite (m.degree_le _) rel.1 rel.2).1
  have rx : Y \ D ⊆ X := sdiff_subset.trans yx
  have small := (degIn_mono (G := G) rx i).trans five.le
  have old : W.erase o.high ⊆ X := by
    simp only [X,afterSwap,exchange,↓reduceIte]
    exact fun v h => mem_insert_of_mem (erase_subset_erase _ o.j.sub h)
  have dis : Disjoint (W.erase o.high) A := Finset.disjoint_left.mpr fun _ h k =>
    (mem_sdiff.mp (out k)).2 (mem_of_mem_erase h)
  have bound := (degIn_mono (G := G) (union_subset old (sub.trans rx)) i).trans five.le
  rw [degIn_union dis] at bound
  change 2 ≤ degIn G (W.erase o.high) i at stay
  have eq := degIn_union (G := G) (disjoint_sdiff (s := A) (t := Y \ D)) i
  rw [union_sdiff_of_subset sub] at eq
  exact ⟨sub,sep,by omega,by omega,small⟩

/-- Even allowing a different cut for the second spare, a split cannot
be shared if the first spare has a shore of private fixed contacts. -/
theorem private_excludes (sub : D ⊆ Y) (cap : ∀ z ∈ D, degIn G Y z ≤ 4)
    (conn : ConnOn G D) (ne : D.Nonempty)
    (hi : i ∈ o.pool) (hj : j ∈ o.pool)
    (off : ∀ z ∈ D, ¬G.Adj i z) (away : ∀ z ∈ D, ¬G.Adj j z)
    (a : A ⊆ Y \ D) (out : A ⊆ fixed G s b \ W) (two : 2 ≤ degIn G A i)
    (sep : ∀ y ∈ A, ∀ z ∈ (Y \ D) \ A, ¬G.Adj y z)
    (other : Divide G (Y \ D) j C) : i = j := by
  obtain ⟨E,h⟩ := across p.paint sub cap conn ne
  obtain ⟨seen,U,u,_,_,l,_⟩ := h i ((o.spare_candidate m sel p blank hi off).blocked p) A
    (o.private_divide m sel p blank hi a out two sep)
  obtain ⟨g,z,k,e⟩ := seen U u
  obtain ⟨_,v,t,f⟩ := (h j ((o.spare_candidate m sel p blank hj away).blocked p) C other).1 U u
  exact (o.sibling i hi).private_component m sel p.sink (o.sibling j hj)
    (l.trans (out.trans sdiff_subset)) g.conn k (mem_sdiff.mp (out (l k))).2 e
    t (mem_sdiff.mp (out (l t))).2 f

omit p blank in
/-- Discard arbitrary edges, retaining just enough to block both
additions. The other spare must now have four neighbours together.
The degree bound on D is only in the retained graph. -/
theorem other_four {H : SimpleGraph V} [DecidableRel H.Adj] {S : Finset V}
    (sink : Sink (P.Move G r K b) s) (le : H ≤ G) (sy : S ⊆ (s b).erase o.high)
    (paint : ColOn H S 4) (sub : D ⊆ S)
    (cap : ∀ z ∈ D, degIn H S z ≤ 4) (conn : ConnOn H D) (ne : D.Nonempty)
    (hi : i ∈ o.pool) (hj : j ∈ o.pool) (diff : i ≠ j)
    (first : Blocked H S D i) (second : Blocked H S D j)
    (out : A ⊆ fixed G s b \ W) (cut : Divide H (S \ D) i A) :
    ∃ U, Component H (S \ D) U ∧ 4 ≤ degIn H U j := by
  obtain ⟨E,h⟩ := across paint sub cap conn ne
  obtain ⟨seen,U,u,_,_,l,_⟩ := h i first A cut
  obtain ⟨g,z,k,e⟩ := seen U u
  have lift : ConnOn G U := by
    intro x xk y yk
    have path := g.conn x xk y yk
    clear yk
    induction path with
    | refl => exact .refl
    | tail _ d ih => exact ih.tail ⟨le d.1,d.2⟩
  have small : degIn H (S \ D) j ≤ 5 := by
    obtain ⟨dep,next⟩ := (o.sibling j hj).move_data m sel
    have rj := (dep.enters m next).1
    have five := ((next.1.1.1 b).1.opposite (m.degree_le _) rj.1 rj.2).1
    apply le_trans _ five.le
    apply card_le_card
    intro y q
    obtain ⟨a,f⟩ := mem_anchors.mp q
    refine mem_anchors.mpr ⟨?_,le f⟩
    simp only [sibling,exchange,↓reduceIte]
    exact mem_insert_of_mem (sy (mem_sdiff.mp a).1)
  rcases four_or_slot paint sub cap conn ne second small with four|⟨T,q,_⟩
  · exact four
  have split : Divide H (S \ D) j T := ⟨q.comp.sub,q.sep,q.left,q.right.trans (by decide),small⟩
  obtain ⟨_,v,t,f⟩ := (h j second T split).1 U u
  exact (diff ((o.sibling i hi).private_component m sel sink (o.sibling j hj)
    (l.trans (out.trans sdiff_subset)) lift k (mem_sdiff.mp (out (l k))).2 (le e)
    t (mem_sdiff.mp (out (l t))).2 (le f))).elim

#print axioms other_four
#print axioms private_excludes
end ThreeEdges.Support.Policy.Offer
