import RedCounts
import MarkChoice

/-! # Restoring terminal pairs and contacts from N to M, XV §4 -/

namespace BK9.V3
open Finset SimpleGraph HighLabels
variable {V : Type*} [DecidableEq V] {J K : SimpleGraph V}
    [DecidableRel J.Adj] [DecidableRel K.Adj]
    {S R T : Finset V} {t : V → Finset V} {m : V → V} {P : Finset (Finset V)}
    {a b c x y u v : V}

/-- Moving high in M, including the moving tip of a protected display. -/
def OffHigh (J : SimpleGraph V) [DecidableRel J.Adj] (S : Finset V)
    (P : Finset (Finset V)) (x : V) :=
  HighAt J S x ∧ ∀ Q ∈ P, x ∉ Q

namespace ProtectedReduction
variable (p : ProtectedReduction J S P t m K R)
include p

theorem off {a} (ha : HighAt K R a) : OffHigh J S P a :=
  ⟨(p.high_iff.mp ha).2.2,p.outside ha⟩

theorem restore_high (ha : HighAt K R a) (hb : HighAt K R b) :
    K.Adj a b ↔ J.Adj a b :=
  p.unmarked ha.1 hb.1 (p.high_iff.mp ha).2.1 (p.high_iff.mp hb).2.1

theorem restore_low (hu : u ∈ lowPart K 4 R) (out : u ∉ protectedSet J S P) :
    u ∈ lowPart J 4 S := by
  obtain ⟨ur,low⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨p.sub ur,(p.unchanged _ ur out).symm.trans low⟩

theorem restore_tip (hu : u ∈ R) (out : u ∉ protectedSet J S P) (ha : HighAt K R a) :
    K.Adj u a ↔ J.Adj u a :=
  p.unmarked hu ha.1 out (p.high_iff.mp ha).2.1

theorem restore (d : LowTriangle K R T x y) (untouched : Disjoint T (protectedSet J S P)) :
    LowTriangle J S T x y := by
  classical
  obtain ⟨dx,dy⟩ := p.tips d
  have out {u} (hu : u ∈ T) : u ∉ protectedSet J S P := Finset.disjoint_left.mp untouched hu
  have sub {u} (hu : u ∈ T) : u ∈ R := (mem_filter.mp (d.low hu)).1
  refine ⟨d.size,fun _ hu => p.restore_low (d.low hu) (out hu),?_,p.sub d.hx,p.sub d.hy,d.ne,
    mt (p.restore_high dx dy).mpr d.missing,?_,?_⟩
  · exact fun _ hu _ hv ne => (p.unmarked (sub hu) (sub hv) (out hu) (out hv)).mp (d.clique _ hu _ hv ne)
  · exact fun _ hu => ((p.restore_tip (sub hu) (out hu) dx).mp (d.first _ hu).symm).symm
  · exact fun _ hu => ((p.restore_tip (sub hu) (out hu) dy).mp (d.second _ hu).symm).symm

end ProtectedReduction
end BK9.V3
