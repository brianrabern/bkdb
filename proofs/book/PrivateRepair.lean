import CommonOutside
import PairRepair

/-! # Disjoint tests for the blank and every spare -/
namespace ThreeEdges.Support.Policy.Offer
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition BK9.V3.Static Palette Relation
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {K : Holds V} {Y W D A : Finset V} {w i j z u : V}
    {o : P.Offer G r K s b w W}

/-- D is the part of one actual witness not present in the common
exterior after placing i. -/
structure Test (o : P.Offer G r K s b w W) (Y : Finset V) (i : V) (D : Finset V) : Prop where
  option : i ∈ o.options
  support : ∃ J T, Witness G (o.atOption i b) J T ∧ T ⊆ insert i Y ∧
    D = T \ insert i (o.outside Y)

variable (o) (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (p : P.BestPaint G r K s b Y) (blank : o.high ∈ s b \ Y)
include m sel p blank in
theorem test (hi : i ∈ o.options) : ∃ D, o.Test Y i D := by
  obtain ⟨_,sub,_,_,bad⟩ := o.option_data m sel p blank hi
  obtain ⟨T,a,J,k,q,_⟩ := exists_criticalOn bad
  exact ⟨_,hi,J,T,⟨a.trans sub,k,q⟩,a,rfl⟩

variable {o}
namespace Test
variable (h : o.Test Y i D)
include h

theorem parts (zd : z ∈ D) : z ∈ Y ∧ z ∈ fixed G s b ∧ z ∉ o.outside Y := by
  obtain ⟨_,_,_,sub,rfl⟩ := h.support
  obtain ⟨a,n⟩ := mem_sdiff.mp zd
  have ys := (mem_insert.mp (sub a)).resolve_left (fun e => n (mem_insert.mpr (.inl e)))
  have no : z ∉ o.outside Y := fun k => n (mem_insert_of_mem k)
  exact ⟨ys,by_contra fun off => no (mem_filter.mpr ⟨ys,.inl off⟩),no⟩

theorem apart : Disjoint (insert i (o.outside Y)) D := by
  obtain ⟨_,_,_,_,rfl⟩ := h.support
  exact disjoint_sdiff

theorem bad : ¬ ColOn G (insert i (o.outside Y) ∪ D) 4 := by
  obtain ⟨J,T,f,_,rfl⟩ := h.support
  intro col
  exact f.critical.bad (colOn_of_subgraph col (fun v k => by
    by_cases a : v ∈ insert i (o.outside Y)
    · exact mem_union_left _ a
    exact mem_union_right _ (mem_sdiff.mpr ⟨k,a⟩)) (fun _ _ _ _ e => f.edges e))

theorem border (zd : z ∈ D) (k : u ∈ o.outside Y) (e : G.Adj z u) :
    ¬ u ∈ fixed G s b :=
  fun f => (h.parts zd).2.2 (o.outside_closed (h.parts zd).1 f k e)

include m sel p
theorem full (zd : z ∈ D) : o.fullAt i z := by
  obtain ⟨_,_,j,_,rfl⟩ := h.support
  exact o.full_seen m sel p h.option ⟨_,_,j,(mem_sdiff.mp zd).1⟩

/-- Even the fixed components containing the two tests are disjoint. -/
theorem separate (g : o.Test Y j A) (ne : i ≠ j) {C : Finset V}
    (comp : Component G (fixed G s b) C) (zd : z ∈ D) (zc : z ∈ C)
    (ua : u ∈ A) (uc : u ∈ C) : False := by
  have shared : o.fullAt j z := by
    intro B k zb
    have eq := k.unique comp zb zc
    subst B
    exact g.full m sel p ua C comp uc
  exact ne (o.unique_full (h.full m sel p zd) h.option shared g.option
    (h.parts zd).1 (h.parts zd).2.2)

include blank
theorem border_release (zd : z ∈ D) (k : u ∈ o.outside Y) (e : G.Adj z u) :
    Release G (o.atOption i b) u := by
  have us := (o.option_data m sel p blank h.option).2.1 (mem_insert_of_mem (o.outside_sub k))
  exact by_contra fun no => h.border zd k e ((fixed_eq m sel p.sink (o.path m sel h.option)).le
    (mem_filter.mpr ⟨us,no⟩))

/-- Reinserting a test gives degree exactly four at each vertex of D,
even with the entire common graph retained. -/
theorem degree (zd : z ∈ D) : degIn G (insert i (o.outside Y) ∪ D) z = 4 := by
  obtain ⟨cur,_,_,ri,_⟩ := o.option_data m sel p blank h.option
  have fz := (fixed_eq m sel p.sink (o.path m sel h.option)).ge (h.parts zd).2.1
  obtain ⟨J,T,f,_,eq⟩ := h.support
  have zt := (mem_sdiff.mp (eq.le zd)).1
  obtain ⟨four,a⟩ := fixed_low m cur.1.1.1 f zt fz
  rw [← four]
  unfold degIn
  rw [a]
  congr 1
  apply Subset.antisymm
  · intro y k
    obtain ⟨yh,e⟩ := mem_anchors.mp k
    refine mem_anchors.mpr ⟨?_,e⟩
    rcases mem_union.mp yh with a|d
    · apply release_closed m cur f zt fz _ e
      rcases mem_insert.mp a with rfl|l
      · exact ri
      exact h.border_release m sel p blank zd l e
    exact (mem_sdiff.mp (eq.le d)).1
  apply filter_subset_filter
  rw [eq,union_sdiff_self_eq_union]
  exact subset_union_right

/-- Any boundary vertex has at most one neighbour in Y outside its
own test and the common graph. -/
theorem spare_edge (zd : z ∈ D) (k : u ∈ o.outside Y) (e : G.Adj z u) :
    degIn G (Y \ (o.outside Y ∪ D)) u ≤ 1 := by
  obtain ⟨cur,sub,_,_,_⟩ := o.option_data m sel p blank h.option
  have ru := h.border_release m sel p blank zd k e
  have cap := ((cur.1.1.1 b).1.opposite (m.degree_le _) ru.1 ru.2).1
  obtain ⟨J,T,f,_,eq⟩ := h.support
  have zt := (mem_sdiff.mp (eq.le zd)).1
  have fz := (fixed_eq m sel p.sink (o.path m sel h.option)).ge (h.parts zd).2.1
  have four := f.lower (release_closed m cur f zt fz ru e)
  have apart : Disjoint T (Y \ (o.outside Y ∪ D)) := by
    apply Finset.disjoint_left.mpr
    intro v vt t
    obtain ⟨vy,n⟩ := mem_sdiff.mp t
    have vi : v ≠ i := fun v => (o.option_data m sel p blank h.option).2.2.1 (v ▸ vy)
    exact n (mem_union_right _ (eq.ge (mem_sdiff.mpr ⟨vt,fun a =>
      n (mem_union_left _ ((mem_insert.mp a).resolve_left vi))⟩)))
  have le := degIn_mono (G := G) (union_subset f.sub
    (show Y \ (o.outside Y ∪ D) ⊆ o.atOption i b from
      sdiff_subset.trans ((subset_insert ..).trans sub))) u
  rw [degIn_union apart,cap] at le
  omega

end Test
#print axioms Test.degree
#print axioms Test.spare_edge
#print axioms Test.separate
end ThreeEdges.Support.Policy.Offer
