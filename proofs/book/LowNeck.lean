import LowComplement
import LowShore

/-! # How many times can a low vertex meet an all-low shore? -/
namespace ThreeEdges.LowShore
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] {J : SimpleGraph V} [DecidableRel J.Adj]
  {T D E : Finset V} {x z : V}

theorem touches (crit : CriticalOn J T) (xt : x ∈ T) (cx : degIn J T x ≤ 5)
    (ds : D ⊆ T.erase x) (ne : D.Nonempty) (dc : ConnOn J D)
    (ld : D ⊆ lowPart J 4 T) (le : E ⊆ lowPart J 4 T)
    (cl : ∀ v ∈ E, ∀ w ∈ T.erase x \ D, J.Adj v w → w ∈ E)
    (ze : z ∈ E) (zx : z ≠ x) (zd : z ∉ D) : ∃ v ∈ D, J.Adj v z := by
  obtain ⟨B,p,k⟩ := component_exists J (mem_sdiff.mpr
    ⟨mem_erase.mpr ⟨zx,(mem_filter.mp (le ze)).1⟩,zd⟩ : z ∈ T.erase x \ D)
  have sub : B ⊆ E := by
    intro y t
    have path := p.conn z k y t
    clear t
    induction path with
    | refl => exact ze
    | tail _ e ih => exact cl _ ih _ (p.sub e.2) e.1
  obtain ⟨A,a,⟨v,l⟩,c,_⟩ := clique crit xt cx ds ne dc ld p (sub.trans le)
  exact ⟨v,a l,c _ (mem_union_right _ l) _ (mem_union_left _ k) (fun e => zd (e ▸ a l))⟩

/-- If the deleted vertex itself is low and misses D, at most one
of its neighbours can be in the closed low region E. -/
theorem thin (crit : CriticalOn J T) (xt : x ∈ T) (cx : degIn J T x = 4)
    (ds : D ⊆ T.erase x) (ne : D.Nonempty) (dc : ConnOn J D)
    (ld : D ⊆ lowPart J 4 T) (le : E ⊆ lowPart J 4 T)
    (cl : ∀ v ∈ E, ∀ w ∈ T.erase x \ D, J.Adj v w → w ∈ E)
    (miss : ∀ v ∈ D, ¬ J.Adj x v) : degIn J E x ≤ 1 := by
  by_contra! big
  obtain ⟨z,k,y,l,n⟩ := one_lt_card.mp big
  obtain ⟨ze,xz⟩ := mem_anchors.mp k
  obtain ⟨ye,xy⟩ := mem_anchors.mp l
  have hit := touches crit xt (by omega) ds ne dc ld le cl ze xz.ne.symm (fun d => miss _ d xz)
  let A := insert x (insert z D)
  have low : A ⊆ lowPart J 4 T :=
    insert_subset (mem_filter.mpr ⟨xt,cx⟩) (insert_subset (le ze) ld)
  have cn := complement_connected crit.crit low
    (attach (attach dc hit) ⟨z,mem_insert_self ..,xz.symm⟩)
  have ys : y ∈ T \ A := mem_sdiff.mpr ⟨(mem_filter.mp (le ye)).1,by
    simp [A,xy.ne.symm,n.symm,show y ∉ D from fun d => miss _ d xy]⟩
  have all (v) (t : v ∈ T \ A) : v ∈ E := by
    have path := cn _ ys _ t
    clear t
    induction path with
    | refl => exact ye
    | tail _ e ih =>
      obtain ⟨r,o⟩ := mem_sdiff.mp e.2
      simp only [A,mem_insert,not_or] at o
      exact cl _ ih _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨o.1,r⟩,o.2.2⟩) e.1
  have bound (v) (t : v ∈ T) : degIn J T v ≤ 4 := by
    by_cases k : v ∈ A
    · exact (mem_filter.mp (low k)).2.le
    exact (mem_filter.mp (le (all v (mem_sdiff.mpr ⟨t,k⟩)))).2.le
  have complete := crit.crit.clique_of_degIn_le (by decide) bound
  obtain ⟨v,h⟩ := ne
  exact miss _ h (complete.1 xt (mem_of_mem_erase (ds h)) (mem_erase.mp (ds h)).1.symm)

#print axioms thin
end ThreeEdges.LowShore
