import TwinColour

/-! # A tip with a true twin. Two ways to force too many contacts. -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {x y w z : V} {R Q D E : Finset V}
open BK9.V3
variable {J : SimpleGraph V} [DecidableRel J.Adj] {W X Y C T : Finset V}
    {K : Holds V} {u v : V}

variable {A B L U : Finset V} {a c : V} {F : SimpleGraph V} [DecidableRel F.Adj]

open LowTriangle
variable {p d : V}

/-- D is the six. Its intersection with the five on the triangle
is exactly the pair C of twins. -/
structure TwinWings (G : SimpleGraph V) (T D C : Finset V) : Prop where
  five : G.IsNClique 5 (T ∪ C)
  six : G.IsNClique 6 D
  three : T.card = 3
  two : C.card = 2
  sub : C ⊆ D
  dis : Disjoint T D

namespace TwinWings
variable (h : TwinWings G T D C)
include h

omit [DecidableRel G.Adj] [Fintype V] in
theorem meet : (T ∪ C) ∩ D = C := by
  rw [union_inter_distrib_right,Finset.disjoint_iff_inter_eq_empty.mp h.dis,
    empty_union,inter_eq_left.mpr h.sub]

theorem limited (m : Reverse.Minimum G) (xc : x ∈ C) (po : p ∉ D) (pt : p ∉ T)
    (xp : G.Adj x p) : degIn G (D \ C) p ≤ 1 := by
  obtain ⟨_,z,_,row,cap⟩ := Tips.edge_wings m h.five h.six (by rw [h.meet,h.two])
  have off : p ∈ Tips.off (T ∪ C) D := by
    have no : p ∉ C := fun k => po (h.sub k)
    simp [Tips.off,po,pt,no]
  have eq := row x (by rw [h.meet]; exact xc)
  have pz := mem_singleton.mp (eq.le (mem_anchors.mpr ⟨off,xp⟩))
  rw [pz]
  apply le_trans _ cap
  unfold Tips.wing
  rw [h.meet]
  exact degIn_mono (sdiff_subset_sdiff subset_union_right (Subset.refl _)) _

theorem bridge (m : Reverse.Minimum G) (ad : a ∈ D \ C) (po : p ∉ D)
    (pt : p ∉ T) (cp : ∀ x ∈ C, G.Adj x p)
    (yo : y ∉ D) (yt : y ∉ T) (yp : y ≠ p) (touch : ∀ t ∈ T, G.Adj y t)
    (do' : d ∉ D) (dt : d ∉ T) (yd : G.Adj y d) (da : G.Adj d a) (dp : G.Adj d p) :
    False := by
  let U := insert p (D ∪ T)
  have sub : C ⊆ U := h.sub.trans (subset_union_left.trans (subset_insert ..))
  have left (t) (ht : t ∈ T) : t ∈ U \ C := mem_sdiff.mpr
    ⟨mem_insert_of_mem (mem_union_right _ ht),fun k => Finset.disjoint_left.mp h.dis ht (h.sub k)⟩
  have right (v) (hv : v ∈ D \ C) : v ∈ U \ C :=
    mem_sdiff.mpr ⟨mem_insert_of_mem (mem_union_left _ (mem_sdiff.mp hv).1),(mem_sdiff.mp hv).2⟩
  have full (x) (hx : x ∈ C) (v) (hv : v ∈ U \ C) : G.Adj x v := by
    obtain ⟨hu,out⟩ := mem_sdiff.mp hv
    have ne : x ≠ v := fun e => out (e ▸ hx)
    rcases mem_insert.mp hu with rfl | k
    · exact cp x hx
    rcases mem_union.mp k with k | k
    · exact h.six.isClique (h.sub hx) k ne
    exact h.five.isClique (mem_union_right _ hx) (mem_union_left _ k) ne
  have far := (Tips.edge_wings m h.five h.six (by rw [h.meet,h.two])).1
  have cross {t v} (ht : t ∈ T) (hv : v ∈ D \ C) : ¬ G.Adj t v :=
    far _ (mem_sdiff.mpr ⟨mem_union_left _ ht,Finset.disjoint_left.mp h.dis ht⟩)
      _ (mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1,fun k => (mem_sdiff.mp hv).2
        ((mem_union.mp k).resolve_left (Finset.disjoint_right.mp h.dis (mem_sdiff.mp hv).1))⟩)
  have sep {t v} (ht : t ∈ T) (hv : v ∈ D \ C) : t ≠ v :=
    fun e => Finset.disjoint_left.mp h.dis ht (e.symm ▸ (mem_sdiff.mp hv).1)
  obtain ⟨i,j,t,ij,it,jt,eq⟩ := card_eq_three.mp h.three
  have hi : i ∈ T := by simp [eq]
  have hj : j ∈ T := by simp [eq]
  have ht : t ∈ T := by simp [eq]
  obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp (show 1 < ((D \ C).erase a).card by
    rw [card_erase_of_mem ad,card_sdiff_of_subset h.sub,h.two,h.six.card_eq]; decide)
  obtain ⟨ua,ud⟩ := mem_erase.mp hu
  obtain ⟨va,vd⟩ := mem_erase.mp hv
  have iu := sep hi ud
  have iv := sep hi vd
  have ju := sep hj ud
  have jv := sep hj vd
  have dis : Disjoint ({i,u} : Finset V) {j,v} := by simp [ij.symm,iv.symm,ju,uv.symm]
  have di : d ≠ p := dp.ne
  refine two_repeats m sub h.two.ge full (left _ hi) (right _ ud) (left _ hj) (right _ vd)
    iu jv dis (cross hi ud) (cross hj vd) (by simp [U,yo,yt,yp]) (by simp [U,do',dt,di])
    yd ⟨t,(mem_sdiff.mp (left _ ht)).1,?_,touch _ ht⟩
    ⟨a,(mem_sdiff.mp (right _ ad)).1,p,mem_insert_self ..,fun e => po (e ▸ (mem_sdiff.mp ad).1),
      ?_,?_,da,dp⟩ ?_
  · simp [it.symm,jt.symm,sep ht ud,sep ht vd]
  · simp [ua.symm,va.symm,(sep hi ad).symm,(sep hj ad).symm]
  · have lt {z} (h : z ∈ T) : p ≠ z := fun e => pt (e.symm ▸ h)
    have rt {z} (h : z ∈ D \ C) : p ≠ z := fun e => po (e.symm ▸ (mem_sdiff.mp h).1)
    simp [lt hi,lt hj,rt ud,rt vd]
  have cheap {E : Finset V} (cl : G.IsNClique 6 E) (inc : E ⊆ insert y (insert d U))
      {z} (hz : z ∈ E) : degIn G (univ \ insert y (insert d U)) z ≤ 4 := by
    have budget := Tips.deleted_neighbors (G := G) (z := z) m
      (sdiff_subset_sdiff (Subset.refl univ) ((erase_subset z E).trans inc))
      (fun _ k => cl.isClique hz (mem_erase.mp k).2 (mem_erase.mp k).1.symm)
    rw [card_erase_of_mem hz,cl.card_eq] at budget
    omega
  have cheapD {z} (hz : z ∈ D \ C) := cheap h.six
    (subset_union_left.trans ((subset_insert ..).trans ((subset_insert ..).trans (subset_insert ..))))
    (mem_sdiff.mp hz).1
  have cheapT {z} (hz : z ∈ T) : degIn G (univ \ insert y (insert d U)) z ≤ 4 := by
    have subT : insert y (T ∪ C) ⊆ insert y (insert d U) :=
      insert_subset_insert _ ((union_subset (subset_union_right.trans (subset_insert ..)) sub).trans
        (subset_insert ..))
    have n : y ∉ T ∪ C := fun k => yo (h.sub ((mem_union.mp k).resolve_left yt))
    have aux := Tips.deleted_neighbors (G := G) (z := z) m
      (sdiff_subset_sdiff (Subset.refl univ) ((erase_subset z _).trans subT)) (by
        intro a ha
        obtain ⟨ne,mem⟩ := mem_erase.mp ha
        rcases mem_insert.mp mem with rfl | k
        · exact (touch _ hz).symm
        exact h.five.isClique (mem_union_left _ hz) k ne.symm)
    rw [card_erase_of_mem (mem_insert_of_mem (mem_union_left _ hz)),card_insert_of_notMem n,
      h.five.card_eq] at aux
    omega
  intro z hz
  simp only [mem_union,mem_insert,mem_singleton] at hz
  rcases hz with (rfl | rfl) | (rfl | rfl)
  · exact cheapT hi
  · exact cheapD ud
  · exact cheapT hj
  exact cheapD vd

end TwinWings
#print axioms TwinWings.bridge
end ThreeEdges.Support.Policy
