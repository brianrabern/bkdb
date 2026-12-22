import InactiveBudget
import DoubledColour

/-! XII §3. Completing the static hypotheses on the graph after identification. -/
namespace BK9.V3.Inactive
open Finset SimpleGraph Static
variable {V : Type*} [DecidableEq V] {G H : SimpleGraph V} [DecidableRel G.Adj]
variable {S U X Q : Finset V} {P : Finset (Finset V)} {T : V → Finset V} {q a b v u : V}
variable {D : Finset V} {Y : V → V} [DecidableRel H.Adj]
variable {L : Finset V} {x t z : V} {B : Finset V → Finset V} {C : V → Finset V}

variable [Finite V] {w : V} {R : Finset V}

namespace Final
variable (m : Final G S P U T Y H X)
include m

theorem cliques (th : Threes G S P U T B C) : Cliques H X (retained P H X) := by
  refine ⟨m.core,?_⟩
  intro R r a ha b hb ne
  obtain ⟨x,hx,hi⟩ := m.core.contains _ r
  by_cases xa : x = a
  · subst x
    exact m.core.star _ r _ ha hi _ hb ne
  by_cases xb : x = b
  · subst x
    exact (m.core.star _ r _ hb hi _ ha ne.symm).symm
  have three : 3 ≤ R.card := by
    have size : ({x,a,b} : Finset V).card = 3 := card_eq_three.mpr ⟨x,a,b,xa,xb,ne,rfl⟩
    rw [← size]
    exact card_le_card (insert_subset hx (insert_subset ha (singleton_subset_iff.mpr hb)))
  by_cases four' : R.card = 4
  · exact m.eight r four' _ ha _ hb ne
  apply m.old _ (m.position r ha) _ (m.position r hb)
  by_contra miss
  have rp := (mem_filter.mp r).1
  have := m.size _ rp
  have s : R.card = 3 := by omega
  rcases th _ rp s _ ha _ hb ne miss with ⟨oa,ob,za,zb⟩ | tips
  · exact m.no_omission m.nonOre rp ha hb ne miss oa ob za zb
  obtain ⟨t,L,h⟩ := tips _ hx (m.live_iff.mp hi).1
  exact Labelled.impossible (show Labelled G S P U T Y H X B C R x t L from ⟨m,h,r,s,hx,hi⟩)

omit [Finite V] in
theorem group_small (hq : q ∈ U) (qr : Q ∈ retained P H X) (wq : w ∈ Q)
    (out : Y q ∉ Q) (e : G.Adj (Y q) w) (r : R ∈ retained P H X) (yr : Y q ∈ R) :
    R.card ≤ 2 := by
  have wr : w ∉ R := fun k =>
    disjoint_left.mp (m.core.disjoint _ qr _ r (fun eq => out (eq ▸ yr))) wq k
  have sub : insert w R ⊆ X := insert_subset (m.position qr wq) (m.position r)
  have dis : Disjoint (insert w R) (T q) := Finset.disjoint_left.mpr fun _ h k =>
    m.avoids (sub h) (mem_biUnion.mpr ⟨q,hq,mem_insert_of_mem k⟩)
  have le := m.no_three hq (sub.trans m.xs) dis
  have hi : ((insert w R).erase (Y q)).card ≤ degIn G (insert w R) (Y q) := by
    apply le_degIn_of_subset (erase_subset ..)
    intro z hz
    obtain ⟨ne,h⟩ := mem_erase.mp hz
    rcases mem_insert.mp h with rfl | k
    · exact e
    exact m.star _ (mem_filter.mp r).1 _ yr (m.live hq) _ k ne.symm
  rw [card_erase_of_mem (mem_insert_of_mem yr),card_insert_of_notMem wr] at hi
  omega

/-- A mark can have no contact with an eight inherited from the active tip.
An order-two group containing the mark already overdraws the charge, and
an ungrouped mark gives exactly the doubled-contact input. -/
theorem no_hit (cl : Cliques H X (retained P H X)) (hq : q ∈ U)
    (r : Q ∈ retained P H X) (f : Q.card = 4) (wq : w ∈ Q) (e : G.Adj (Y q) w) : False := by
  have qp := (mem_filter.mp r).1
  have out := m.no_eight hq qp f
  have wx := m.position r wq
  have yx := m.kept (m.live hq)
  have edge := m.old _ yx _ wx e
  have low : w ∈ lowPart H 4 X := by
    apply (m.core.high_or_low wx).resolve_left
    intro k
    have h := m.separate _ (m.live_iff.mp k).1 _ (m.live hq) e.symm
    rw [m.group_eq qp wq] at h
    exact out h
  have wl : w ∈ eightLows H X (retained P H X) :=
    mem_filter.mpr ⟨low,by rw [m.core.group_eq r wq,f]⟩
  have cap := m.mark_cap hq
  by_cases free : Y q ∈ ungrouped X (retained P H X)
  · rw [ungrouped_receipts free] at cap
    exact Doubled.impossible (show Doubled H X (retained P H X) (Y q) w from ⟨cl,free,wl,edge,cap⟩)
  obtain ⟨s,ys⟩ := m.core.on_group (mem_sdiff.mpr ⟨yx,free⟩)
  have small := m.group_small hq r wq out e s ys
  obtain ⟨x,hx,hi⟩ := m.core.contains _ s
  have chargeW := cl.extra_eight wl
  have pos : 0 < degIn (exterior H (retained P H X)) (lowPart H 4 X) w :=
    degIn_pos_iff.mpr ⟨Y q,m.mark_low hq,edge.symm,by rw [m.core.group_eq r wq];exact out⟩
  have chargeY := m.core.low_charge (m.mark_low hq)
  have b := cost_three m.core (mem_filter.mp hi).1 yx wx
    (fun eq => disjoint_left.mp StaticCore.high_low hi (eq ▸ m.mark_low hq))
    (fun eq => disjoint_left.mp StaticCore.high_low hi (eq ▸ low)) e.ne
  rw [charge,ite_eq_left hi,m.core.group_eq s hx] at b
  omega

theorem single_after (cl : Cliques H X (retained P H X))
    (r : Q ∈ retained P H X) (f : Q.card = 4) (hv : v ∈ X \ Q) : degIn H Q v ≤ 1 := by
  obtain ⟨vx,out⟩ := mem_sdiff.mp hv
  have qp := (mem_filter.mp r).1
  have unm (w) (h : w ∈ Q) : w ∉ U.image Y := by
    intro k
    obtain ⟨q,hq,rfl⟩ := mem_image.mp k
    exact m.no_eight hq qp f h
  by_cases k : v ∈ U.image Y
  · obtain ⟨q,hq,rfl⟩ := mem_image.mp k
    have qo : q ∉ Q := fun h => disjoint_left.mp (m.off _ qp) h hq
    apply le_trans _ (m.single _ qp f q (mem_sdiff.mpr ⟨m.sub hq,qo⟩))
    apply card_le_card
    intro w hw
    obtain ⟨wq,e⟩ := mem_anchors.mp hw
    rcases m.source _ vx _ (m.position r wq) (unm _ wq) e with g | ⟨z,hz,eq,g⟩
    · exact (m.no_hit cl hq r f wq g).elim
    exact mem_anchors.mpr ⟨wq,m.inj hz hq eq ▸ g⟩
  apply le_trans _ (m.single _ qp f v (mem_sdiff.mpr ⟨m.xs vx,out⟩))
  apply card_le_card
  intro w hw
  obtain ⟨wq,e⟩ := mem_anchors.mp hw
  exact mem_anchors.mpr ⟨wq,m.back vx (m.position r wq) k (unm _ wq) e⟩

theorem static (th : Threes G S P U T B C) : Static H X (retained P H X) :=
  ⟨m.core,(m.cliques th).clique,fun _ r f _ h => m.single_after (m.cliques th) r f h⟩

end Final

theorem Data.static_of_nonOre (m : Data G S P U T) (th : Threes G S P U T B C)
    (n : ¬FiveOreOn G S) :
    ∃ Y X, ∃ H : SimpleGraph V, ∃ _ : DecidableRel H.Adj,
      Final G S P U T Y H X ∧ Static H X (retained P H X) := by
  obtain ⟨Y,d⟩ := m.displays
  obtain ⟨A,K,dec,k⟩ := d.reduce (D := U) Subset.rfl
  have result : Final G S P U T Y K A := ⟨k,n⟩
  exact ⟨Y,A,K,dec,result,result.static th⟩

/-- XII §3 with the final XI exclusion exposed separately. -/
theorem Data.ore_of_static (m : Data G S P U T) (th : Threes G S P U T B C)
    (exclude : ∀ (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V)
      (R : Finset (Finset V)), Static H X R → False) : FiveOreOn G S := by
  by_contra n
  obtain ⟨_,A,K,dec,_,s⟩ := m.static_of_nonOre th n
  exact exclude K A _ s

end BK9.V3.Inactive
