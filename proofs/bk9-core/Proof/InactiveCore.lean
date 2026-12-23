import InactiveStage

/-! XII §3. Exactly those groups with a surviving high are retained. -/
namespace BK9.V3.Inactive
open Finset SimpleGraph Static
variable {V : Type*} [DecidableEq V] {G H : SimpleGraph V} [DecidableRel G.Adj]
variable {S U X Q : Finset V} {P : Finset (Finset V)} {T : V → Finset V} {q a b v u : V}
variable {D : Finset V} {Y : V → V} [DecidableRel H.Adj]

abbrev retained (P : Finset (Finset V)) (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V) :=
  P.filter fun Q => (Q ∩ highs H X).Nonempty

structure Final (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (P : Finset (Finset V)) (U : Finset V) (T : V → Finset V) (Y : V → V)
    (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V) : Prop
    extends Stage G S P U T Y U H X where
  nonOre : ¬ FiveOreOn G S

namespace Final
variable (m : Final G S P U T Y H X)
include m

theorem avoids (vx : v ∈ X) : v ∉ labels U T := (mem_sdiff.mp (m.shore ▸ vx)).2

theorem live_iff : v ∈ highs H X ↔ v ∈ active G S U ∧ v ∉ U.image Y := by
  constructor
  · intro h
    obtain ⟨vx,d⟩ := mem_filter.mp h
    rw [m.degree _ vx] at d
    have no : v ∉ U.image Y := by intro k; rw [ite_eq_left k] at d; omega
    rw [ite_eq_right no] at d
    exact ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨m.xs vx,d⟩,fun k =>
      m.avoids vx (mem_biUnion.mpr ⟨v,k,mem_insert_self ..⟩)⟩,no⟩
  rintro ⟨h,k⟩
  refine mem_filter.mpr ⟨m.kept h,?_⟩
  rw [m.degree _ (m.kept h),ite_eq_right k]
  exact (mem_filter.mp (mem_sdiff.mp h).1).2

theorem mark_low (hq : q ∈ U) : Y q ∈ lowPart H 4 X := by
  have h := m.kept (m.live hq)
  exact mem_filter.mpr ⟨h,by rw [m.degree _ h,ite_eq_left (mem_image_of_mem Y hq)]⟩

theorem back (vx : v ∈ X) (ux : u ∈ X) (nv : v ∉ U.image Y) (nu : u ∉ U.image Y)
    (e : H.Adj v u) : G.Adj v u := by
  rcases m.source _ vx _ ux nu e with k | ⟨r,hr,h,_⟩
  · exact k
  exact (nv (mem_image.mpr ⟨r,hr,h⟩)).elim

theorem high_edge (a : v ∈ highs H X) (b : u ∈ highs H X) (e : H.Adj v u) : G.Adj v u :=
  m.back (mem_filter.mp a).1 (mem_filter.mp b).1 (m.live_iff.mp a).2 (m.live_iff.mp b).2 e

theorem position (h : Q ∈ retained P H X) : Q ⊆ X := by
  obtain ⟨hp,x,k⟩ := mem_filter.mp h
  obtain ⟨xq,hi⟩ := mem_inter.mp k
  obtain ⟨xa,xn⟩ := m.live_iff.mp hi
  intro v hv
  rw [m.shore]
  refine mem_sdiff.mpr ⟨m.support _ hp hv,?_⟩
  intro lab
  obtain ⟨q,hq,b⟩ := mem_biUnion.mp lab
  rcases mem_insert.mp b with rfl | t
  · exact disjoint_left.mp (m.off _ hp) hv hq
  have ne : x ≠ v := fun eq => m.active_off xa (eq.symm ▸ lab)
  exact xn (mem_image.mpr ⟨q,hq,(m.only_tip hq t xa (m.star _ hp _ xq xa _ hv ne)).symm⟩)

omit m in
theorem grouped (h : u ∈ highs H X) (k : u ∈ group P v) : u ∈ group (retained P H X) v := by
  obtain ⟨Q,hp,vq,uq⟩ := mem_group.mp k
  exact mem_group.mpr ⟨Q,mem_filter.mpr ⟨hp,u,mem_inter.mpr ⟨uq,h⟩⟩,vq,uq⟩

theorem mark_cap (hq : q ∈ U) : receipts H X (retained P H X) (Y q) ≤ 1 := by
  apply le_trans _ (m.tip_cap _ hq)
  apply card_le_card
  intro w h
  obtain ⟨wh,e⟩ := mem_anchors.mp h
  obtain ⟨wa,wn⟩ := m.live_iff.mp wh
  refine mem_anchors.mpr ⟨wa,?_⟩
  rcases m.source _ (m.kept (m.live hq)) _ (mem_filter.mp wh).1 wn e.1 with g | ⟨r,hr,k,f⟩
  · exact (e.2 (grouped wh (m.separate _ (m.live hq) _ wa g))).elim
  exact m.inj hr hq k ▸ f

theorem cap_receipts (h : v ∈ lowPart H 4 X) : receipts H X (retained P H X) v ≤ 2 := by
  by_cases k : v ∈ U.image Y
  · obtain ⟨q,hq,rfl⟩ := mem_image.mp k
    exact (m.mark_cap hq).trans (by decide)
  obtain ⟨vx,d⟩ := mem_filter.mp h
  rw [m.degree _ vx,ite_eq_right k] at d
  apply le_trans _ (m.low_cap _ (mem_filter.mpr ⟨m.xs vx,d⟩))
  apply card_le_card
  intro w hw
  obtain ⟨wh,e⟩ := mem_anchors.mp hw
  obtain ⟨wa,wn⟩ := m.live_iff.mp wh
  exact mem_anchors.mpr ⟨wa,m.back vx (mem_filter.mp wh).1 k wn e.1,fun g => e.2 (grouped wh g)⟩

theorem core : StaticCore H X (retained P H X) := by
  refine ⟨m.survivor,fun k => m.nonOre (m.reverse k),m.limit,fun _ h => m.position h,
    fun _ h => m.size _ (mem_filter.mp h).1,
    fun _ h _ k => m.disjoint _ (mem_filter.mp h).1 _ (mem_filter.mp k).1,?_,?_,?_,?_,
    fun _ h => m.cap_receipts h⟩
  · intro Q h
    obtain ⟨v,hv⟩ := (mem_filter.mp h).2
    exact ⟨v,mem_inter.mp hv⟩
  · intro v hv
    obtain ⟨Q,h,b⟩ := m.cover _ (m.live_iff.mp hv).1
    exact ⟨Q,mem_filter.mpr ⟨h,v,mem_inter.mpr ⟨b,hv⟩⟩,b⟩
  · intro Q h v hv hi u hu ne
    exact m.old _ (m.position h hv) _ (m.position h hu)
      (m.star _ (mem_filter.mp h).1 _ hv (m.live_iff.mp hi).1 _ hu ne)
  intro v hv u hu e
  exact grouped hu (m.separate _ (m.live_iff.mp hv).1 _ (m.live_iff.mp hu).1 (m.high_edge hv hu e))

end Final
end BK9.V3.Inactive
