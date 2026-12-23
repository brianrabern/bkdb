import MarkContacts
import WitnessLabels

/-! # From the protected labels in M to the marked graph N -/

namespace BK9.V3
open Finset SimpleGraph HighLabels
variable {V : Type*} [DecidableEq V] {G K : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel K.Adj]
    {S R : Finset V} {P : Finset (Finset V)} {t : V → Finset V} {m : V → V}

structure ProtectedReduction (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (P : Finset (Finset V)) (t : V → Finset V) (m : V → V)
    (K : SimpleGraph V) [DecidableRel K.Adj] (R : Finset V) : Prop
    extends MarkReduction G S (protectedSet G S P) t m K R where
  labels : HighLabels G S P
  label : ∀ x ∈ protectedSet G S P, insert x (t x) ∈ P ∧ HighAt G S (m x) ∧
    ∀ Q ∈ P, m x ∉ Q
  all_labels : ∀ Q ∈ P, ∃ x ∈ protectedSet G S P, Q = insert x (t x)

omit [DecidableRel K.Adj] in
theorem HighLabels.contract [Finite V] (lab : HighLabels G S P)
    (h : CriticalOn G S) (ore : FiveOreOn G S) (cap : ∀ v ∈ S, degIn G S v ≤ 5) :
    ∃ (t : V → Finset V) (m : V → V) (K : SimpleGraph V) (_ : DecidableRel K.Adj) (R : Finset V),
      ProtectedReduction G S P t m K R := by
  obtain ⟨t,m,f,info,all⟩ := lab.family (lab.low_split h ore cap) cap
  obtain ⟨K,inst,R,p⟩ := f.contract h ore cap lab.covered
  exact ⟨t,m,K,inst,R,p,lab,info,all⟩

namespace ProtectedReduction
variable (p : ProtectedReduction G S P t m K R)
include p

theorem label_count : P.card = (protectedSet G S P).card := by
  let f (x : V) := insert x (t x)
  have eq : P = (protectedSet G S P).image f := by
    ext Q
    exact ⟨fun hq => by
      obtain ⟨x,hx,eq⟩ := p.all_labels Q hq
      exact mem_image.mpr ⟨x,hx,eq.symm⟩, fun hq => by
      obtain ⟨x,hx,eq⟩ := mem_image.mp hq
      exact eq ▸ (p.label _ hx).1⟩
  have inj : Set.InjOn f ↑(protectedSet G S P) := by
    intro x hx y hy eq
    obtain ⟨a,_,_,only⟩ := p.labels.single _ (p.label x hx).1
    have yq : y ∈ f x := eq.symm ▸ (show y ∈ f y from mem_insert_self ..)
    exact (only _ (mem_insert_self ..) (mem_protected.mp hx).1).trans
      (only y yq (mem_protected.mp hy).1).symm
  exact (congrArg card eq).trans (card_image_of_injOn inj)

theorem size_labels : S.card = R.card + 4 * P.card := by rw [p.label_count]; exact p.size

theorem outside {u : V} (hu : HighAt K R u) : ∀ Q ∈ P, u ∉ Q := by
  obtain ⟨_,out,hi⟩ := p.high_iff.mp hu
  exact fun Q hq uq => out (mem_protected.mpr ⟨hi,Q,hq,uq⟩)

theorem high_cliques {a b x : V} (ha : HighAt K R a) (hb : HighAt K R b)
    (hx : HighAt K R x) (ne : a ≠ b) (ax : K.Adj a x) (bx : K.Adj b x) : K.Adj a b := by
  obtain ⟨ar,ao,ah⟩ := p.high_iff.mp ha
  obtain ⟨br,bo,bh⟩ := p.high_iff.mp hb
  obtain ⟨xr,xo,xh⟩ := p.high_iff.mp hx
  exact (p.unmarked ar br ao bo).mpr (p.labels.outside _ _ _ ah bh xh
    (p.outside ha) (p.outside hb) (p.outside hx) ne
    ((p.unmarked ar xr ao xo).mp ax) ((p.unmarked br xr bo xo).mp bx))

theorem moving_high {u : V} (hu : HighAt G S u) (outside : ∀ Q ∈ P, u ∉ Q)
    (unused : ∀ x ∈ protectedSet G S P, u ≠ m x) : HighAt K R u := by
  have out : u ∉ protectedSet G S P := fun h => by
    obtain ⟨Q,hq,uq⟩ := (mem_protected.mp h).2
    exact outside Q hq uq
  have keep : survives (protectedSet G S P) t m u := by
    intro x hx
    exact ⟨unused _ hx,fun ut => outside _ (p.label _ hx).1 (mem_insert_of_mem ut)⟩
  exact p.high_iff.mpr ⟨(p.support _).mpr ⟨hu.1,keep⟩,out,hu⟩

end ProtectedReduction
end BK9.V3
