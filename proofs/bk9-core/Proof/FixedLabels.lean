import MarkedPools

/-! # Fixed label contacts at other displays, XV §5.1 -/

namespace BK9.V3.Slots
open Finset SimpleGraph HighLabels BK9.V3.Partition Displays.WitnessPlacement
open scoped Classical
variable {A N V : Type*} [DecidableEq V] [Fintype V]
    {F : Restriction A N V} {G J I : SimpleGraph V} [DecidableRel G.Adj]
    {s t : A} {S U T W R : Finset V} {P Q : Finset (Finset V)}
    {p y x z a b c i : V} {X Z n : N} {M : MovingFamily G F}

/-- Label families may vary with the witnesses. Their records in the
fixed book must nevertheless be the same or disjoint. -/
def FixedLabels (M : MovingFamily G F) :=
  ∀ {s t J I S W P Q A B}, M.occurs s J S P → M.occurs t I W Q →
    A ∈ P → B ∈ Q → A = B ∨ Disjoint A B

namespace MarkedSide
variable [DecidableRel J.Adj] (f : MarkedSide M s J S P U T p y x z a b c X Z)
include f

theorem p_fixed (t) : p ∈ F.H t :=
  (F.fixed_H f.protected_fixed s t).mp ((M.positions f.occurs).inside f.shape.fresh.hx)

theorem pc : ¬ G.Adj p c := by
  intro adj
  obtain ⟨B,h⟩ := M.primary s
  have w := (M.inputs f.occurs).witness
  have high := f.shape.dp w.critical (w.critical_cap h M.bound)
  have mem : c ∈ anchors G (F.H s) p := mem_anchors.mpr
    ⟨w.sub (mem_filter.mp f.shape.c_low).1,adj⟩
  rw [← M.high_contacts f.occurs high,f.shape.q,mem_insert,mem_insert] at mem
  exact mem.elim f.shape.ac.symm fun g => g.elim f.shape.bc.symm (f.shape.unmarked _ (by simp)).1

theorem not_strong (sep : CandidateSeparation G F) (cx : c ∈ F.family.pool X)
    (uniq : M.PartnerUnique) : ¬ M.strong y := by
  intro st
  obtain ⟨t,I,inst,W,Q,R,q,j,occ,d,_,oj,adj⟩ := st
  have eq := uniq X y f.mate.2 s t p q (show M.pair s y p from ⟨J,_,S,P,T,f.occurs,f.shape.fresh.swap⟩)
    (show M.pair t y q from ⟨I,_,W,Q,R,occ,d.swap⟩)
  subst q
  have w := (M.inputs f.occurs).witness
  obtain ⟨B,h⟩ := M.primary s
  have high := f.shape.dp w.critical (w.critical_cap h M.bound)
  have other := (M.tips occ d).1
  have fix : ∀ u ∈ anchors J S p, ∀ k, u ∉ F.family.pool k := by
    intro u hu
    rw [f.shape.q,mem_insert,mem_insert] at hu
    rcases hu with rfl | rfl | m
    · exact f.a_fixed sep cx
    · exact f.swap.a_fixed sep cx
    · exact fun _ => (M.inputs f.occurs).fixed f.shape.label (mem_insert_of_mem m)
  have same : anchors J S p = anchors I W p := by
    apply eq_of_subset_of_card_le
    · intro u hu
      obtain ⟨us,e⟩ := mem_anchors.mp hu
      rw [M.high_contacts occ other]
      exact mem_anchors.mpr ⟨(F.fixed_H (fix _ hu) s t).mp (w.sub us),w.edges e⟩
    · exact other.2.le.trans high.2.ge
  obtain ⟨k,_,jk⟩ := (M.positions occ).moving oj
  exact fix _ (same.symm ▸ (mem_anchors.mpr ⟨oj.1.1,adj⟩ : j ∈ anchors I W p)) k jk

end MarkedSide
end BK9.V3.Slots
