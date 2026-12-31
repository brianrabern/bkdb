import ExteriorReach
import LowChild

/-! # A lone exterior high separates with the spare -/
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

include m sel sink a f
omit sink [DecidableRel J.Adj] in
theorem ReturnOn.contact_fixed (h : Component G (S \ D) U) (off : Disjoint U W)
    (k : z ∈ U) (e : J.Adj i z) : z ∈ fixed G s b \ W := by
  have old := mem_erase.mp (a.here (mem_sdiff.mp (h.sub k)).1)
  have n := disjoint_left.mp off k
  have d := ((o.sibling i f.spare).move_data m sel).1
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨old.2,fun r =>
    n (d.all_contacts m old.2 ((d.meets m sel r old.1).mpr (f.wit.edges e))).1⟩,n⟩

omit sink a in
theorem ReturnOn.movable (hi : HighAt J T u) :
    u ∉ fixed G (o.afterSwap i) b := by
  have cur := (o.ready.domain.along m sel (.single (o.choose_spare m sel f.spare))).cur
  exact fun h => (mem_filter.mp h).2 (release_high m cur f.wit hi)

omit a in
theorem ReturnOn.unfixed (hi : HighAt J T u) : u ∉ fixed G s b :=
  fun h => f.movable m sel hi ((fixed_eq m sel sink (.single (o.choose_spare m sel f.spare))).ge h)

/-- Grow D through lows, stopping before the spare. The complement
stays connected. A lone high cannot reach the spare directly, so some
low vertices are left on the far side of this pair. -/
theorem ReturnOn.lone_pair (h : Component G (S \ D) U) (off : Disjoint U W)
    (hu : u ∈ U) (high : HighAt J T u)
    (only : ∀ v ∈ U, HighAt J T v → v = u) :
    ∃ A B, PairShores J T A B i u ∧ B ⊆ U ∧ B ⊆ lowPart J 4 T := by
  let M := (lowPart J 4 T).erase i
  obtain ⟨d,hd⟩ := a.ne
  have ns : i ∉ S := fun k => (o.sibling i f.spare).away (mem_of_mem_erase (a.here k))
  have sub : D ⊆ M := by
    intro z k
    have zt := f.contains m sel sink a k
    exact mem_erase.mpr ⟨fun e => ns (e ▸ a.sub k),mem_filter.mpr ⟨zt,(f.full a k zt).1⟩⟩
  obtain ⟨C,c,dc⟩ := component_exists J (sub hd)
  have ds : D ⊆ C := fun z k => c.contains dc
    (Reach.mono (f.connected m sel sink a d hd z k) sub)
  have low := c.sub.trans (erase_subset ..)
  have uc : u ∉ C := fun k => (by decide : (5:ℕ) ≠ 4)
    (high.2.symm.trans (mem_filter.mp (low k)).2)
  have ic : i ∉ C := fun k => (mem_erase.mp (c.sub k)).1 rfl
  have iu : i ∉ U := fun k => ns (mem_sdiff.mp (h.sub k)).1
  have n : i ≠ u := fun e => iu (e.symm ▸ hu)
  let B := ((T \ C) ∩ U).erase u
  let A := ((T.erase i).erase u) \ B
  have left : d ∈ A := by
    refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun e => uc (e ▸ dc),mem_erase.mpr
      ⟨fun e => ic (e ▸ dc),f.contains m sel sink a hd⟩⟩,?_⟩
    exact fun k => (mem_sdiff.mp (mem_inter.mp (mem_of_mem_erase k)).1).2 dc
  have right : B.Nonempty := by
    obtain ⟨x,k,v,t,y,e⟩ := exists_crossing
      (LowShore.complement_connected f.wit.critical.crit low c.conn)
      (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨high.1,uc⟩)) (singleton_nonempty u)
      (mem_sdiff.mpr ⟨f.mem,ic⟩) (by simpa using n)
    rw [mem_singleton.mp k] at e
    have vi : v ≠ i := by
      rintro rfl
      exact f.unfixed m sel sink high (mem_sdiff.mp (f.contact_fixed m sel a h off hu e.symm)).1
    have vu := h.closed _ hu _ (mem_sdiff.mpr
      ⟨f.rest (mem_erase.mpr ⟨vi,(mem_sdiff.mp t).1⟩),fun l => (mem_sdiff.mp t).2 (ds l)⟩)
      (f.wit.edges e)
    exact ⟨v,mem_erase.mpr ⟨fun q => y (mem_singleton.mpr q),mem_inter.mpr ⟨t,vu⟩⟩⟩
  have bs : B ⊆ (T.erase i).erase u := by
    intro v k
    obtain ⟨vu,r⟩ := mem_erase.mp k
    obtain ⟨t,w⟩ := mem_inter.mp r
    exact mem_erase.mpr ⟨vu,mem_erase.mpr ⟨fun e => iu (e ▸ w),(mem_sdiff.mp t).1⟩⟩
  have bu : B ⊆ U := fun v k => (mem_inter.mp (mem_of_mem_erase k)).2
  have bl : B ⊆ lowPart J 4 T := by
    intro v k
    have vt := mem_of_mem_erase (mem_of_mem_erase (bs k))
    have cur := (o.ready.domain.along m sel (.single (o.choose_spare m sel f.spare))).cur
    have := capJ m cur f.wit _ vt
    have := f.wit.critical.min_degree vt
    have no : degIn J T v ≠ 5 := fun eq => (mem_erase.mp k).1 (only _ (bu k) ⟨vt,eq⟩)
    exact mem_filter.mpr ⟨vt,by omega⟩
  refine ⟨A,B,⟨?_,?_,?_,n,disjoint_sdiff.symm,⟨d,left⟩,right,?_⟩,bu,bl⟩
  · unfold A
    rw [sdiff_union_of_subset bs,insert_erase (mem_erase.mpr ⟨n.symm,high.1⟩),insert_erase f.mem]
  · unfold A
    rw [sdiff_union_of_subset bs]
    exact fun k => notMem_erase _ _ (mem_of_mem_erase k)
  · unfold A
    rw [sdiff_union_of_subset bs]
    simp
  intro v k y l e
  obtain ⟨t,out⟩ := mem_sdiff.mp k
  obtain ⟨vu,r⟩ := mem_erase.mp t
  have vc : v ∉ C := fun a => (mem_sdiff.mp (mem_inter.mp (mem_of_mem_erase l)).1).2
    (c.closed _ a _ (mem_erase.mpr ⟨(mem_erase.mp (mem_of_mem_erase (bs l))).1,bl l⟩) e)
  have hit := h.closed _ (bu l) _ (mem_sdiff.mpr ⟨f.rest r,fun a => vc (ds a)⟩) (f.wit.edges e.symm)
  exact out (mem_erase.mpr ⟨vu,mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_of_mem_erase r,vc⟩,hit⟩⟩)

#print axioms ReturnOn.lone_pair
end ThreeEdges.Support.Policy.Offer
