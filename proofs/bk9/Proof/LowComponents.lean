import ContactSlots

/-! # Components and connected two-regular graphs on finite sets -/

namespace BK9.V3.Static
open Finset SimpleGraph GallaiForest
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {D C Q S : Finset V} {v w : V}

structure Component (G : SimpleGraph V) (D C : Finset V) : Prop where
  sub : C ⊆ D
  nonempty : C.Nonempty
  conn : ConnOn G C
  closed : ∀ v ∈ C, ∀ w ∈ D, G.Adj v w → w ∈ C

omit [DecidableEq V] in
theorem component_exists (G : SimpleGraph V) (hv : v ∈ D) :
    ∃ C, Component G D C ∧ v ∈ C := by
  classical
  let C := D.filter (Reach G D v)
  have vc : v ∈ C := mem_filter.mpr ⟨hv,.refl⟩
  have path (u) (hu : Reach G D v u) : Reach G C v u := by
    induction hu with
    | refl => exact .refl
    | tail h e ih => exact ih.tail ⟨e.1,mem_filter.mpr ⟨e.2,h.tail e⟩⟩
  exact ⟨C,⟨filter_subset ..,⟨v,vc⟩,connOn_of_root vc (fun u hu => path u (mem_filter.mp hu).2),
    fun u hu w hw e => mem_filter.mpr ⟨hw,(mem_filter.mp hu).2.tail ⟨e,hw⟩⟩⟩,vc⟩

namespace Component
variable (p : Component G D C)
include p

omit [DecidableEq V] in
theorem contains (hv : v ∈ C) (path : Reach G D v w) : w ∈ C := by
  induction path with
  | refl => exact hv
  | tail _ e ih => exact p.closed _ ih _ e.2 e.1

omit [DecidableEq V] in
theorem unique (q : Component G D Q) (hv : v ∈ C) (hw : v ∈ Q) : C = Q := by
  exact Subset.antisymm
    (fun w h => q.contains hw (Reach.mono (p.conn _ hv _ h) p.sub))
    (fun w h => p.contains hv (Reach.mono (q.conn _ hw _ h) q.sub))

omit [DecidableEq V] in
theorem degree [DecidableRel G.Adj] (hv : v ∈ C) :
    degIn G C v = degIn G D v := by
  apply congrArg card
  ext w
  rw [mem_anchors,mem_anchors]
  exact ⟨fun h => ⟨p.sub h.1,h.2⟩,fun h => ⟨p.closed _ hv _ h.1 h.2,h.2⟩⟩

end Component

omit [DecidableEq V] in
theorem list_components {L : V → Finset ℕ}
    (h : ∀ C, Component G D C → ListCol G C L) : ListCol G D L := by
  classical
  choose C hC mem using fun v : (↑D : Set V) => component_exists G v.2
  let r (v : (↑D : Set V)) : {E // Component G D E} := ⟨C v,hC v⟩
  choose c valid proper using fun z : {E // Component G D E} => h z.val z.property
  let col (v : V) := if h : v ∈ D then c (r ⟨v,h⟩) v else 0
  refine ⟨col,fun v hv => ?_,?_⟩
  · unfold col
    rw [dite_eq_left hv]
    exact valid (r ⟨v,hv⟩) v (mem ⟨v,hv⟩)
  intro v hv w hw e
  let a : (↑D : Set V) := ⟨v,hv⟩
  let b : (↑D : Set V) := ⟨w,hw⟩
  have k := (hC a).closed _ (mem a) w hw e
  have eq := (hC a).unique (hC b) k (mem b)
  unfold col
  rw [dite_eq_left hv,dite_eq_left hw]
  change c (r a) v ≠ c (r b) w
  rw [show r b = r a from Subtype.ext eq.symm]
  exact proper (r a) v (mem a) w k e

variable [DecidableRel G.Adj]

/-- A connected two-regular graph remains connected after deleting a vertex.
Each component left on deletion would need two edges to the deleted vertex,
by the parity of its degree sum. -/
theorem two_regular (conn : ConnOn G D) (reg : ∀ v ∈ D, degIn G D v = 2) :
    TwoConnOn G D := by
  refine ⟨conn,?_⟩
  intro z hz a ha b hb
  obtain ⟨C,p,ac⟩ := component_exists G ha
  have sub := p.sub.trans (erase_subset ..)
  have out : z ∉ C := fun h => notMem_erase _ _ (p.sub h)
  have eq : crossing G C (D \ C) = degIn G C z := by
    apply sum_eq_single_of_mem z (mem_sdiff.mpr ⟨hz,out⟩)
    intro w hw ne
    obtain ⟨wd,no⟩ := mem_sdiff.mp hw
    apply card_eq_zero.mpr
    exact filter_eq_empty_iff.mpr (fun v hv e =>
      no (p.closed _ hv w (mem_erase.mpr ⟨ne,wd⟩) e.symm))
  have sum : 2 * C.card = degreeSum G C + degIn G C z := by
    rw [← eq,crossing_comm,degreeSum,crossing,← sum_add_distrib]
    have two (v) (hv : v ∈ C) :
        degIn G C v + degIn G (D \ C) v = 2 := by
      rw [← degIn_union disjoint_sdiff,union_sdiff_of_subset sub,reg v (sub hv)]
    rw [sum_const_nat two,mul_comm]
  have pos : 0 < degIn G C z := by
    obtain ⟨u,hu,w,hw,n,e⟩ := exists_crossing conn sub p.nonempty hz out
    have wz : w = z := by
      by_contra ne
      exact n (p.closed _ hu w (mem_erase.mpr ⟨ne,hw⟩) e)
    exact degIn_pos_iff.mpr ⟨u,hu,wz ▸ e.symm⟩
  have ep := potential_eq G C
  have dp := potential_degreeSum G C
  have cap := degIn_mono (G := G) sub z
  have same : anchors G C z = anchors G D z := by
    apply eq_of_subset_of_card_le (filter_subset_filter _ sub)
    change degIn G D z ≤ degIn G C z
    have := reg z hz
    omega
  have bc : b ∈ C := by
    by_contra no
    have ne := (mem_erase.mp hb).1
    obtain ⟨u,hu,w,hw,n,e⟩ := exists_crossing conn (insert_subset hz sub)
      (insert_nonempty z C) (mem_erase.mp hb).2 (by simp [ne,no])
    have wz : w ≠ z := by rintro rfl; exact n (mem_insert_self ..)
    apply n
    apply mem_insert_of_mem
    rcases mem_insert.mp hu with rfl | k
    · exact (mem_anchors.mp (same.symm ▸ (show w ∈ anchors G D u from mem_anchors.mpr ⟨hw,e⟩))).1
    · exact p.closed _ k w (mem_erase.mpr ⟨wz,hw⟩) e
  exact Reach.mono (p.conn _ ac _ bc) p.sub

end BK9.V3.Static
