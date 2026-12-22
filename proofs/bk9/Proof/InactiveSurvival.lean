import ProtectedReduction

/-! XII §4. A simultaneous reduction retains exactly the labels disjoint
from all chosen terminal displays, including for the empty family. -/
namespace BK9.V3.MarkReduction
open Finset
variable {V : Type*} [DecidableEq V] {J K : SimpleGraph V}
  [DecidableRel J.Adj] [DecidableRel K.Adj] {W Z R Q : Finset V}
  {t : V → Finset V} {m : V → V} {P : Finset (Finset V)} {v x : V}
  (d : MarkReduction J W Z t m K R)
include d

theorem away_iff :
    v ∈ R \ Z ↔ v ∈ W ∧ ∀ x ∈ Z, v ∉ display (t x) x (m x) := by
  rw [mem_sdiff,d.support]
  constructor
  · rintro ⟨⟨h,s⟩,n⟩
    refine ⟨h,fun x hx => ?_⟩
    simp only [display,mem_insert,not_or]
    exact ⟨fun e => n (e ▸ hx),s _ hx⟩
  rintro ⟨h,e⟩
  refine ⟨⟨h,fun x hx => ?_⟩,fun k => e _ k (mem_insert_self ..)⟩
  have a := e _ hx
  simp only [display,mem_insert,not_or] at a
  exact a.2

theorem intact (lab : HighLabels J W P) (h : Q ∈ P) (vq : v ∈ Q) (a : v ∈ R \ Z) :
    Q ⊆ R \ Z := by
  obtain ⟨w,avoid⟩ := d.away_iff.mp a
  obtain ⟨sub,four,cl⟩ := lab.fours _ h
  intro u hu
  refine d.away_iff.mpr ⟨sub hu,?_⟩
  intro x hx
  have tr := d.family.terminal _ hx
  have vr : v ∈ LowTriangle.rest W (t x) x (m x) := mem_sdiff.mpr ⟨w,avoid _ hx⟩
  have ur := tr.four_disjoint sub four cl (d.bound _ tr.hx) (d.bound _ tr.hy) vq vr hu
  exact (mem_sdiff.mp ur).2

theorem labels_after (lab : HighLabels J W P) :
    HighLabels K R (P.filter fun Q => Q ⊆ R \ Z) := by
  have high {v} (a : v ∈ R \ Z) (h : HighAt J W v) : HighAt K R v :=
    d.high_iff.mpr ⟨(mem_sdiff.mp a).1,(mem_sdiff.mp a).2,h⟩
  have edge {u v} (a : u ∈ R \ Z) (b : v ∈ R \ Z) : K.Adj u v ↔ J.Adj u v :=
    d.unmarked (mem_sdiff.mp a).1 (mem_sdiff.mp b).1 (mem_sdiff.mp a).2 (mem_sdiff.mp b).2
  have away {v} (hv : HighAt K R v)
      (off : ∀ Q ∈ P.filter (fun Q => Q ⊆ R \ Z), v ∉ Q) : ∀ Q ∈ P, v ∉ Q := by
    obtain ⟨vr,no,_⟩ := d.high_iff.mp hv
    exact fun _ h k => off _ (mem_filter.mpr ⟨h,d.intact lab h k (mem_sdiff.mpr ⟨vr,no⟩)⟩) k
  refine ⟨?_,fun _ h _ k => lab.disjoint _ (mem_filter.mp h).1 _ (mem_filter.mp k).1,?_,?_⟩
  · intro Q h
    obtain ⟨hp,sub⟩ := mem_filter.mp h
    obtain ⟨_,sz,cl⟩ := lab.fours _ hp
    exact ⟨sub.trans sdiff_subset,sz,fun _ hu _ hv ne =>
      (edge (sub hu) (sub hv)).mpr (cl _ hu _ hv ne)⟩
  · intro Q h
    obtain ⟨hp,sub⟩ := mem_filter.mp h
    obtain ⟨v,hv,hi,one⟩ := lab.single _ hp
    exact ⟨v,hv,high (sub hv) hi,fun _ k b => one _ k (d.high_iff.mp b).2.2⟩
  intro a b x ha hb hx oa ob ox ne ae be
  obtain ⟨ar,az,ah⟩ := d.high_iff.mp ha
  obtain ⟨br,bz,bh⟩ := d.high_iff.mp hb
  obtain ⟨xr,xz,xh⟩ := d.high_iff.mp hx
  exact (d.unmarked ar br az bz).mpr (lab.outside _ _ _ ah bh xh (away ha oa) (away hb ob)
    (away hx ox) ne ((d.unmarked ar xr az xz).mp ae) ((d.unmarked br xr bz xz).mp be))

end BK9.V3.MarkReduction
