import CommonRim

/-! # Every private contact leads to a high of its own witness -/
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

omit [DecidableRel L.Adj] in
theorem ReturnOn.high_from (g : o.ReturnOn S j L R) (diff : i ≠ j)
    (h : Component G (S \ D) U) (zt : z ∈ T) (zu : z ∈ U)
    (fix : z ∈ fixed G s b \ W) (iz : G.Adj i z) :
    ∃ v ∈ U, HighAt J T v ∧ Reach J (T.erase i \ D) z v := by
  have zs := mem_sdiff.mp (h.sub zu)
  have out : i ∉ S := fun k => (o.sibling i f.spare).away (mem_of_mem_erase (a.here k))
  have dsub : D ⊆ T.erase i := fun y k => mem_erase.mpr
    ⟨fun eq => out (eq ▸ a.sub k),f.contains m sel sink a k⟩
  obtain ⟨B,p,zb⟩ := component_exists J (mem_sdiff.mpr
    ⟨mem_erase.mpr ⟨iz.ne.symm,zt⟩,zs.2⟩ : z ∈ T.erase i \ D)
  have bu : B ⊆ U := by
    intro v k
    have path := p.conn z zb v k
    clear k
    induction path with
    | refl => exact zu
    | tail _ e ih =>
      exact h.closed _ ih _ (sdiff_subset_sdiff f.rest Subset.rfl (p.sub e.2))
        (f.wit.edges e.1)
  have cur := (o.ready.domain.along m sel (.single (o.choose_spare m sel f.spare))).cur
  have cap := capJ m cur f.wit
  by_contra no
  have low : B ⊆ lowPart J 4 T := by
    intro v k
    have vt := mem_of_mem_erase (mem_sdiff.mp (p.sub k)).1
    have n : degIn J T v ≠ 5 := fun eq => no ⟨v,bu k,⟨vt,eq⟩,Reach.mono (p.conn z zb v k) p.sub⟩
    have := cap v vt
    have := f.wit.critical.min_degree vt
    exact mem_filter.mpr ⟨vt,by omega⟩
  have ld : D ⊆ lowPart J 4 T := fun v k =>
    let t := f.contains m sel sink a k
    mem_filter.mpr ⟨t,(f.full a k t).1⟩
  obtain ⟨E,ed,⟨v,k⟩,cl,_⟩ := LowShore.clique f.wit.critical f.mem (cap _ f.mem) dsub
    a.ne (f.connected m sel sink a) ld p low
  have edge := cl _ (mem_union_right _ k) _ (mem_union_left _ zb) (fun e => zs.2 (e ▸ ed k))
  have zr := (g.rim m sel sink a (ed k) zs.1 (f.wit.edges edge)).1
  exact diff (g.private_owner m sel sink f.spare zr fix iz)

#print axioms ReturnOn.high_from
end ThreeEdges.Support.Policy.Offer
