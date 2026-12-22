import InactiveTransport

/-! XII §4. The original protected displays and the inactive subfamily.
Identifying an inactive display in §3 used its active tip as representative.
The protected reduction uses the protected high instead. The two descriptions
agree on the triangle and the pair of original tips. -/
namespace BK9.V3.Partition
open Finset Static HighLabels
variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj] {W D U Q R : Finset V}
  {T : V → Finset V} {x y z u v a b i : V} {p q : Position V}

variable {K : SimpleGraph V} [DecidableRel K.Adj] {t : V → Finset V} {f : V → V}

namespace Descent
variable (d : Descent G J q D W)
include d

/-- Every recorded H label met by a witness high is precisely its terminal
four, and the opposite tip is a moving high. -/
theorem recorded_terminal (hx : HighAt J W x) (h : q.right i = some (Q,z)) (xq : x ∈ Q) :
    ∃ y, OffHigh J W (protectedFours q J W) y ∧ LowTriangle J W (Q.erase x) x y := by
  have lab := mem_protectedFours.mpr
    (show (∃ j u, q.right j = some (Q,u)) ∧ ∃ v ∈ Q, v ∈ highs J W from
      ⟨⟨i,z,h⟩,x,xq,mem_filter.mpr hx⟩)
  obtain ⟨s,n,c⟩ := d.labels.fours _ lab
  obtain ⟨y,hi,tr⟩ := d.splits.terminal_of_four _ s n c _ xq hx
  refine ⟨y,⟨hi,d.labels.mate_outside tr ?_ hi.2.le⟩,tr⟩
  rwa [insert_erase xq]

/-- The triangle in the contracted family can be read directly from the
recorded four, with no choice of a second triangle in this witness. -/
theorem recorded_pair (r : ProtectedReduction J W (protectedFours q J W) t f K R)
    (hx : HighAt J W x) (h : q.right i = some (Q,z)) (xq : x ∈ Q) :
    x ∈ protectedSet J W (protectedFours q J W) ∧ t x = Q.erase x ∧
      OffHigh J W (protectedFours q J W) (f x) := by
  have a : x ∈ protectedSet J W (protectedFours q J W) :=
    protected_iff.mpr ⟨hx,fun off => off _ _ _ h xq⟩
  obtain ⟨y,_,tr⟩ := d.recorded_terminal hx h xq
  exact ⟨a,((r.family.terminal _ a).unique_display tr hx.2.le).1,(r.label _ a).2⟩

end Descent

namespace WitnessGroups
variable (s : WitnessGroups G J p q D W U T)
include s

theorem classify_high (hx : HighAt J W x) :
    (x ∈ U ∧ x ∈ protectedSet J W (protectedFours q J W)) ∨
      (x ∈ Inactive.active J W U ∧ x ∈ protectedSet J W (protectedFours q J W)) ∨
      x ∈ movingHighs q J W := by
  by_cases u : x ∈ U
  · exact .inl ⟨u,s.inactive_protected u⟩
  by_cases k : x ∈ protectedSet J W (protectedFours q J W)
  · exact .inr (.inl ⟨mem_sdiff.mpr ⟨mem_filter.mpr hx,u⟩,k⟩)
  exact .inr (.inr (mem_sdiff.mpr ⟨mem_filter.mpr hx,k⟩))

theorem same_inactive {Y : V → V}
    (displays : Inactive.Displays J W (activeGroups G J q.B W U) U T Y)
    (r : ProtectedReduction J W (protectedFours q J W) t f K R) (hx : x ∈ U) :
    t x = T x ∧ f x = Y x ∧ OffHigh J W (protectedFours q J W) (Y x) := by
  have p := s.inactive_protected hx
  have eq := (r.family.terminal _ p).unique_display (displays.tips _ hx).swap
    (s.cap _ (mem_filter.mp (s.inactive hx)).1)
  exact ⟨eq.1,eq.2,eq.2 ▸ (r.label _ p).2⟩

theorem reduce_protected (bounds : GroupBounds G J p q D W U) (ore : FiveOreOn J W) :
    ∃ (Y : V → V) (tri : V → Finset V) (mate : V → V) (N : SimpleGraph V)
      (_ : DecidableRel N.Adj) (A : Finset V),
      Inactive.Displays J W (activeGroups G J q.B W U) U T Y ∧
      ProtectedReduction J W (protectedFours q J W) tri mate N A ∧
      (∀ x ∈ U, tri x = T x ∧ mate x = Y x ∧ OffHigh J W (protectedFours q J W) (Y x)) ∧
      W.card = A.card + 4 * (protectedFours q J W).card := by
  obtain ⟨Y,disp⟩ := (s.data bounds).displays
  obtain ⟨tri,mate,N,dec,A,r⟩ := (s.descent_of_ore bounds ore).all_protected
  exact ⟨Y,tri,mate,N,dec,A,disp,r,fun _ hx => s.same_inactive disp r hx,r.size_labels⟩

end WitnessGroups
end BK9.V3.Partition
