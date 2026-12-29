import BlankTrial
import PaletteExits
import SpareContacts
import TwoNeutral

/-! # Simultaneous constraints on the old exits, before any swap -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.V3.Partition Relation Palette
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {K : Holds V} {Y W A B : Finset V} {x w : V}
    {J : SimpleGraph V} [DecidableRel J.Adj] {c d : V → ℕ}

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (p : P.BestPaint G r K s b Y)
include m sel p

/-- The two shores may be coloured independently. Each exterior
component is charged only for the pairs at old *release* exits.
No hypothesis on the number of exits or on other uncoloured vertices. -/
theorem BestPaint.exits (blank : x ∈ s b \ Y)
    (dep : P.Departure G r K s b x w J W)
    (next : (P.chosen G r).current K (exchange s b x w))
    (old : A = W.erase x) (cov : Y = A ∪ B) (dis : Disjoint A B)
    (lo : 2 ≤ degIn G A w) (hi : degIn G A w ≤ 3)
    (pc : Paint G A 4 c) (pd : Paint G B 4 d)
    (few : ∀ C, Component G B C → Palette.Room 4 (types G C (A \ fixed G s b) d c)) :
    ∃ C, Component G B C ∧ anchors G B w = anchors G C w ∧
      available G B 4 w d ×ˢ available G A 4 w c ⊆ types G C (A \ fixed G s b) d c ∧
      (available G B 4 w d).card + (available G A 4 w c).card = 3 ∧ degIn G A w + degIn G B w = 5 := by
  classical
  subst A
  let t := exchange s b x w
  have step : P.Move G r K b s t := ⟨J,_,W,x,w,dep,rfl,next⟩
  have bad := p.swap blank dep.outside step
  have part : insert w Y ⊆ t b := by
    simp only [t,exchange,↓reduceIte]
    exact insert_subset_insert _ (fun v h =>
      mem_erase.mpr ⟨fun e => (mem_sdiff.mp blank).2 (e ▸ h),p.sub h⟩)
  have cap := degIn_mono (G := G) ((subset_insert ..).trans part) w
  have rw := (dep.enters m next).1
  have five : degIn G (t b) w = 5 := ((next.1.1.1 b).1.opposite (m.degree_le _) rw.1 rw.2).1
  rw [cov,degIn_union dis,five] at cap
  have out : w ∉ W.erase x ∪ B := by rw [← cov]; exact fun h => dep.outside (p.sub h)
  obtain ⟨T,sub,F,le,crit,supp⟩ := exists_criticalOn bad
  have f : Witness G (t b) F T := ⟨sub.trans part,le,crit⟩
  have badF : ¬ ColOn F (insert w (W.erase x ∪ B)) 4 := by
    rw [← cov]
    exact fun h => crit.bad (colOn_of_subgraph h sub (fun _ _ _ _ e => e))
  refine host le badF out dis pc pd hi (by omega) cap ?_ few
  intro u ua v vb edge
  obtain ⟨ut,vt⟩ := supp edge
  have h := (dep.cut_sub m sel p.sink next .refl next f).1
    (show (u,v) ∈ cutEdges G (W.erase x ∩ T) ((T \ W.erase x).erase w) from
      mem_cutEdges.mpr ⟨mem_inter.mpr ⟨ua,ut⟩,mem_erase.mpr
        ⟨fun e => out (mem_union_right _ (e ▸ vb)),mem_sdiff.mpr
          ⟨vt,disjoint_right.mp dis vb⟩⟩,le edge⟩)
  exact mem_sdiff.mpr ⟨ua,(mem_sdiff.mp (mem_cutEdges.mp h).1).2⟩

/-- The same component test, with the same colourings, applies to every
spare of the row. The bounds on old contacts now follow from the offer. -/
theorem Offer.all_pairs (o : P.Offer G r K s b w W) (blank : o.high ∈ s b \ Y)
    (old : A = W.erase o.high) (cov : Y = A ∪ B) (dis : Disjoint A B)
    (pc : Paint G A 4 c) (pd : Paint G B 4 d)
    (few : ∀ C, Component G B C → Palette.Room 4 (types G C (A \ fixed G s b) d c)) :
    ∀ i ∈ o.pool, ∃ C, Component G B C ∧ anchors G B i = anchors G C i ∧
      available G B 4 i d ×ˢ available G A 4 i c ⊆ types G C (A \ fixed G s b) d c ∧
      (available G B 4 i d).card + (available G A 4 i c).card = 3 ∧ degIn G A i + degIn G B i = 5 := by
  intro i hi
  let q : P.Offer G r K s b i W := { o with spare := hi }
  obtain ⟨dep,next⟩ := q.move_data m sel
  exact p.exits m sel blank dep next old cov dis
    (old.symm ▸ q.two_stay m sel dep) (old.symm ▸ q.three_old m sel p.sink dep next)
    pc pd few

omit m sel p in
/-- With three colours between the lists there is no room for
even one more complete row of the rectangle. -/
private theorem recover {E : Finset (ℕ × ℕ)} {L R : Finset ℕ}
    (small : Palette.Room 4 E) (rect : L ×ˢ R ⊆ E)
    (size : L.card + R.card = 3) (pos : R.Nonempty) :
    ∀ i, i ∈ L ↔ ∀ a ∈ R, (i,a) ∈ E := by
  intro i
  refine ⟨fun h a k => rect (mem_product.mpr ⟨h,k⟩),fun h => ?_⟩
  by_contra no
  have le := small (insert i L) R (insert_nonempty ..) pos (by
    rintro ⟨u,v⟩ k
    obtain ⟨hu,hv⟩ := mem_product.mp k
    rcases mem_insert.mp hu with e|k
    · rw [show u = i from e]
      exact h v hv
    exact rect (mem_product.mpr ⟨k,hv⟩))
  rw [card_insert_of_notMem no] at le
  omega

/-- Two spares using the same exterior component and the same old
palette have exactly the same exterior palette, even on a large cut. -/
theorem Offer.same_list (o : P.Offer G r K s b w W) (blank : o.high ∈ s b \ Y)
    (old : A = W.erase o.high) (cov : Y = A ∪ B) (dis : Disjoint A B)
    (pc : Paint G A 4 c) (pd : Paint G B 4 d)
    (few : ∀ C, Component G B C → Palette.Room 4 (types G C (A \ fixed G s b) d c))
    {i j : V} (hi : i ∈ o.pool) (hj : j ∈ o.pool)
    {C : Finset V} (k : Component G B C)
    (left : 0 < degIn G C i) (right : 0 < degIn G C j)
    (same : available G A 4 i c = available G A 4 j c) :
    available G B 4 i d = available G B 4 j d := by
  have all := o.all_pairs m sel p blank old cov dis pc pd few
  have read (v) (hv : v ∈ o.pool) (meets : 0 < degIn G C v) :
      ∀ z, z ∈ available G B 4 v d ↔
        ∀ a ∈ available G A 4 v c, (z,a) ∈ types G C (A \ fixed G s b) d c := by
    obtain ⟨D,l,eq,rect,size,_⟩ := all v hv
    obtain ⟨u,h⟩ := card_pos.mp meets
    have dc := l.unique k (mem_anchors.mp (eq.le
      (filter_subset_filter _ k.sub h))).1 (mem_anchors.mp h).1
    subst D
    apply recover (few C k) rect size
    let q : P.Offer G r K s b v W := { o with spare := hv }
    obtain ⟨dep,next⟩ := q.move_data m sel
    have bound : degIn G A v ≤ 3 := old.symm ▸ q.three_old m sel p.sink dep next
    have : 4 ≤ (available G A 4 v c).card + degIn G A v := slots
    exact card_pos.mp (by omega)
  ext z
  rw [read i hi left z,read j hj right z,same]

#print axioms Offer.all_pairs
#print axioms Offer.same_list
end ThreeEdges.Support.Policy
