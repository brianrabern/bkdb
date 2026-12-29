import SharedRepair

/-! # Shared releases of different pairs are separated in the common graph -/
namespace ThreeEdges.Support.Policy.Offer
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition BK9.V3.Static
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {K : Holds V} {Y W D A C T : Finset V} {w i j k l z u v : V}
    {o : P.Offer G r K s b w W} {J : SimpleGraph V}

/-- The two tests using u may come from arbitrary choices of witnesses. -/
structure Between (o : P.Offer G r K s b w W) (Y : Finset V) (u i j : V) : Prop where
  mem : u ∈ o.outside Y
  ne : i ≠ j
  first : ∃ D, o.Test Y i D ∧ ∃ z ∈ D, G.Adj u z
  second : ∃ A, o.Test Y j A ∧ ∃ z ∈ A, G.Adj u z

/-- Direct adjacency or contact through fixed vertices of the common graph. -/
def Joined (o : P.Offer G r K s b w W) (Y : Finset V) (u v : V) :=
  G.Adj u v ∨ ∃ C ⊆ fixed G s b ∩ o.outside Y, ConnOn G C ∧
    (∃ a ∈ C, G.Adj u a) ∧ ∃ b ∈ C, G.Adj v b

theorem Joined.symm (h : o.Joined Y u v) : o.Joined Y v u := by
  rcases h with e|⟨C,s,c,a,b⟩
  · exact .inl e.symm
  exact .inr ⟨C,s,c,b,a⟩

namespace Between
variable (h : o.Between Y u i j)
include h

theorem symm : o.Between Y u j i := ⟨h.mem,h.ne.symm,h.second,h.first⟩

theorem shared : o.Shared Y u := by
  obtain ⟨D,a,x,hx,e⟩ := h.first
  obtain ⟨A,b,y,hy,g⟩ := h.second
  exact ⟨h.mem,i,j,D,A,a,b,h.ne,x,hx,e,y,hy,g⟩

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (p : P.BestPaint G r K s b Y) (blank : o.high ∈ s b \ Y)
include m sel p blank

/-- In every witness containing u the candidate belongs to its pair. -/
theorem only (hk : k ∈ o.options) (f : Witness G (o.atOption k b) J T)
    (sub : T ⊆ insert k Y) (ut : u ∈ T) : k ∈ ({i,j} : Finset V) := by
  let B := insert k (o.outside Y)
  let L := T \ B
  have g : o.Test Y k L := ⟨hk,J,T,f,sub,rfl⟩
  have low := f.lower ut
  have small := (h.shared.bounds m sel p blank g).1
  have lt : (anchors G B u).card < (anchors G T u).card := lt_of_lt_of_le
    (lt_of_le_of_lt small (by decide : 3 < 4)) low
  obtain ⟨z,zt,out⟩ := exists_mem_notMem_of_card_lt_card lt
  obtain ⟨t,e⟩ := mem_anchors.mp zt
  have zl : z ∈ L := mem_sdiff.mpr ⟨t,fun b => out (mem_anchors.mpr ⟨b,e⟩)⟩
  obtain ⟨D,a,x,hx,ex⟩ := h.first
  obtain ⟨A,b,y,hy,ey⟩ := h.second
  by_cases eq : i = k
  · simp [eq]
  have yz : y = z := singleton_injective ((a.one_other m sel p blank b h.ne hx h.mem ex.symm y hy ey).symm.trans
    (a.one_other m sel p blank g eq hx h.mem ex.symm z zl e))
  exact mem_insert_of_mem (mem_singleton.mpr (by_contra fun n =>
    Finset.disjoint_left.mp (g.disjoint m sel p b n) zl (yz ▸ hy)))

/-- In the first test using u every neighbour still in the common
graph is compulsory. This includes the first step of a fixed path. -/
private theorem carries (g : o.Between Y v k l) (path : o.Joined Y u v) :
    i ∈ ({k,l} : Finset V) := by
  obtain ⟨D,a,x,hx,ex⟩ := h.first
  obtain ⟨I,U,f,sub,eq⟩ := a.support
  have cur := (o.option_data m sel p blank a.option).1
  have same := fixed_eq m sel p.sink (o.path m sel a.option)
  have ut := release_closed m cur f (mem_sdiff.mp (eq.le hx)).1
    (same.ge (a.parts hx).2.1) (a.border_release m sel p blank hx h.mem ex.symm) ex.symm
  have keep (y) (ye : y ∈ o.outside Y) (e : G.Adj u y) : y ∈ U := by
    have sub' : U ⊆ insert i (o.outside Y) ∪ D := by
      rw [eq,union_sdiff_self_eq_union]
      exact subset_union_right
    have exactN := eq_of_subset_of_card_le (filter_subset_filter (G.Adj u) sub')
      ((h.shared.bounds m sel p blank a).2.trans (f.lower ut))
    exact (mem_anchors.mp (exactN.ge (mem_anchors.mpr
      ⟨mem_union_left _ (mem_insert_of_mem ye),e⟩))).1
  apply g.only m sel p blank a.option f sub
  rcases path with edge|⟨C,cs,c,⟨y,yc,uy⟩,z,zc,vz⟩
  · exact keep v g.mem edge
  have fixedC : C ⊆ fixed G (o.atOption i) b := cs.trans (inter_subset_left.trans same.ge)
  apply fixed_contact m cur f fixedC c yc (keep y (mem_inter.mp (cs yc)).2 uy) zc vz.symm
  obtain ⟨_,d,y',a',e⟩ := g.first
  have vs := (o.option_data m sel p blank a.option).2.1 (mem_insert_of_mem (o.outside_sub g.mem))
  exact by_contra fun no => d.border a' g.mem e.symm (same.le (mem_filter.mpr ⟨vs,no⟩))

theorem same_pair (g : o.Between Y v k l) (path : o.Joined Y u v) :
    ({i,j} : Finset V) = {k,l} := by
  exact Subset.antisymm
    (insert_subset (h.carries m sel p blank g path)
      (singleton_subset_iff.mpr (h.symm.carries m sel p blank g path)))
    (insert_subset (g.carries m sel p blank h path.symm)
      (singleton_subset_iff.mpr (g.symm.carries m sel p blank h path.symm)))

#print axioms only
#print axioms same_pair
end Between
end ThreeEdges.Support.Policy.Offer
