import CoreRival

/-! # Outside neighbours stay short whenever the spare is absent -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.V3.Partition Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t : Sides V} {b : Bool} {K : Holds V}
    {C D A B Q R W T : Finset V} {v w x y z i : V}
    {J : SimpleGraph V} [DecidableRel J.Adj]

variable {u : Sides V} (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) s)
    (o : P.Offer G r K s b i W)
include m sel sink o

/-- Walk until the first entry. Before it nobody adjacent to
this contact can leave, including on that very step. -/
theorem Offer.always_short (fix : z ∈ fixed G s b \ W) (e : G.Adj i z)
    (path : ReflTransGen (P.Move G r K b) s t) (off : i ∉ t b) :
    z ∈ P.holes G r K t b := by
  have zf := (mem_sdiff.mp fix).1
  apply mem_hole_iff.mpr
  refine ⟨(fixed_eq m sel sink path).ge zf,?_⟩
  by_contra no
  have stays (u : Sides V) (h : ReflTransGen (P.Move G r K b) t u) :
      i ∉ u b ∧ degIn G (t b) z ≤ degIn G (u b) z := by
    induction h with
    | refl => exact ⟨off,le_rfl⟩
    | @tail l k p step ih =>
      have full := path.trans p
      have zl := (mem_filter.mp ((fixed_eq m sel sink full).ge zf)).1
      have cap : degIn G (k b) z ≤ degIn G (t b) z :=
        le_of_not_gt fun lt => no ⟨k,p.tail step,lt⟩
      obtain ⟨J,dec,T,x,y,d,rfl,_⟩ := step
      have miss : ¬ G.Adj z x := fun a =>
        o.private_unseen m sel sink fix e full ih.1
          ⟨J,T,d.witness,(d.all_contacts m zl a.symm).1⟩
      have eq := d.step_degree m z
      rw [ite_eq_right miss] at eq
      have := ih.2
      have ne : i ≠ y := by
        rintro rfl
        rw [ite_eq_left e.symm] at eq
        omega
      exact ⟨by simp [exchange,ne,ih.1],by omega⟩
  obtain ⟨p,k,h⟩ := o.visit m sel
  exact (stays p ((sink _ path).trans k)).1 h

/-- Every departure of this spare, even under a different witness,
has two specified holes at *every* position omitting the spare. -/
theorem Offer.later_departure (path : ReflTransGen (P.Move G r K b) s t)
    (d : P.Departure G r K t b i w J T) :
    ∃ Z ⊆ T ∩ fixed G t b, 2 ≤ Z.card ∧
      ∀ u, ReflTransGen (P.Move G r K b) s u → i ∉ u b → Z ⊆ P.holes G r K u b := by
  refine ⟨anchors G (fixed G s b \ W) i,?_,o.two_outside m sel,?_⟩
  · intro z h
    obtain ⟨l,e⟩ := mem_anchors.mp h
    have f := (fixed_eq m sel sink path).ge (mem_sdiff.mp l).1
    exact mem_inter.mpr ⟨(d.all_contacts m (mem_filter.mp f).1 e).1,f⟩
  intro u h k z a
  exact o.always_short m sel sink (mem_anchors.mp a).1 (mem_anchors.mp a).2 h k

#print axioms Offer.always_short
#print axioms Offer.later_departure
end ThreeEdges.Support.Policy
