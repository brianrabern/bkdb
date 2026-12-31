import PassageCost

/-! # The exterior alternative on an actual union of witnesses -/
namespace ThreeEdges.Support.Policy.Offer
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.V3.Partition Relation GallaiForest
open ThreeEdges.Boundary.Links
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool} {K : Holds V}
    {Y W D A C : Finset V} {w i j z : V}

variable (o : P.Offer G r K s b w W) (m : Reverse.Minimum G)
    (sel : P.Selected G r K) (p : P.BestPaint G r K s b Y)
    (blank : o.high ∈ s b \ Y)

variable (sink : Sink (P.Move G r K b) s)
    {H : SimpleGraph V} [DecidableRel H.Adj] {U S : Finset V}

include o m sel p blank

/-- Work only on a union of actual witnesses. Choose it before the
separator. No visibility or colouring hypothesis on the remaining
component is needed. -/
theorem exterior_alternative :
    ∃ S ⊆ Y, (∀ i ∈ o.pool, ¬ColOn G (insert i S) 4) ∧
      (∀ u ∈ S, ∃ i ∈ o.pool, Seen G (o.afterSwap i b) u) ∧
      ∀ D ⊆ S, D.Nonempty → ConnOn G D → (∀ z ∈ D, degIn G S z ≤ 4) →
        (∀ i ∈ o.pool, ∀ z ∈ D, ¬G.Adj i z) →
        (∃ y ∈ S \ D, ∃ z ∈ S \ D, (y,z) ∈ exitSet G s b W) ∨
        ∃ U, Component G (S \ D) U ∧ Disjoint U W ∧
          (∀ i ∈ o.pool, ∃ z ∈ U, z ∈ fixed G s b \ W ∧ G.Adj i z) ∧
          o.pool.card ≤ 2 * (U \ fixed G s b).card := by
  have family (i) (hi : i ∈ o.pool) :
      ∃ A ⊆ Y, ¬ColOn G (insert i A) 4 ∧ ∀ u ∈ A, Seen G (o.afterSwap i b) u := by
    have n : i ≠ o.high := fun e => (o.sibling i hi).away (e.symm ▸ o.ready.here o.hrow)
    obtain ⟨_,sub,_,_,bad⟩ := o.option_data m sel p blank (mem_insert_of_mem hi)
    rw [atOption,ite_eq_right n] at sub
    obtain ⟨T,t,J,h,k,_⟩ := exists_criticalOn bad
    have f : Witness G (o.afterSwap i b) J T := ⟨t.trans sub,h,k⟩
    refine ⟨T.erase i,fun v a => (mem_insert.mp (t (mem_of_mem_erase a))).resolve_left
      (mem_erase.mp a).1,fun q => k.bad (colOn_of_subgraph q ?_ (fun _ _ _ _ e => h e)),
      fun u a => ⟨J,T,f,mem_of_mem_erase a⟩⟩
    intro v l
    by_cases r : v = i
    · exact mem_insert.mpr (.inl r)
    exact mem_insert_of_mem (mem_erase.mpr ⟨r,l⟩)
  choose! A sub bad seen using family
  let S := o.pool.biUnion A
  have sy : S ⊆ Y := biUnion_subset.mpr sub
  have fails (i) (h : i ∈ o.pool) : ¬ColOn G (insert i S) 4 := fun col =>
    bad i h (col.mono (insert_subset_insert i (subset_biUnion_of_mem A h)))
  have use (u) (h : u ∈ S) : ∃ i ∈ o.pool, Seen G (o.afterSwap i b) u := by
    obtain ⟨i,k,l⟩ := mem_biUnion.mp h
    exact ⟨i,k,seen i k u l⟩
  refine ⟨S,sy,fails,use,fun D ds ne conn cap miss => ?_⟩
  by_cases found : ∃ y ∈ S \ D, ∃ z ∈ S \ D, (y,z) ∈ exitSet G s b W
  · exact .inl found
  have here : S ⊆ (s b).erase o.high := fun v k => mem_erase.mpr
    ⟨fun e => (mem_sdiff.mp blank).2 (e ▸ sy k),p.sub (sy k)⟩
  have block (i) (h : i ∈ o.pool) : Blocked G S D i :=
    ⟨fun k => (o.sibling i h).away (p.sub (sy k)),fails _ h,miss _ h⟩
  obtain ⟨U,u,d,hit,live⟩ := o.common_exterior m sel p.sink le_rfl here
    (p.paint.mono sy) ds cap conn ne block (fun y i z j _ e => found ⟨y,i,z,j,e⟩)
  refine .inr ⟨U,u,d,hit,?_⟩
  let _ : Nonempty V := ⟨w⟩
  choose! owner mem vis using use
  let L := U \ fixed G s b
  have ls : L ⊆ S := sdiff_subset.trans (u.sub.trans sdiff_subset)
  have n := o.charge m sel p.sink le_rfl u.conn hit live owner
    (fun v h => ⟨mem v (ls h),vis v (ls h)⟩)
  change (o.pool \ L.image owner).card ≤ L.card at n
  have k := le_card_sdiff (L.image owner) o.pool
  have l : (L.image owner).card ≤ L.card := card_image_le
  change o.pool.card ≤ 2 * L.card
  omega

#print axioms exterior_alternative
end ThreeEdges.Support.Policy.Offer
