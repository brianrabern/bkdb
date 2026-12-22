import ThreeTipsExterior
import SmallTests

/-! A353 v2 XV §1. The low outside the triangle at a protected tip
with a moving neighbour was on H at the joint reference. -/

namespace BK9.V3.Partition
open Finset Static Inactive Relation HighLabels

variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj] {W D U Q R X : Finset V}
  {T : V → Finset V} {x y z u v a b i : V} {p q : Position V}
  {l k : Lift V}

namespace Joint
variable (j : Joint G p D l k) (m : Reverse.Minimum G)
include j m

/-- A present H vertex from reference B completes its transported four.
All its reference B neighbours still on B are on this same four. -/
theorem arrived_four (old : u ∈ l.state.B) (own : u ∈ k.state.H) :
    ∃ I, Changing G p D k I ∧ Completes G (k.rows I) u ∧
      ∀ z ∈ l.state.B, z ∈ k.state.B → G.Adj u z → z ∈ k.rows I := by
  have mob : Histories.Mobile G p D l u := ⟨k,j.path,own⟩
  obtain ⟨I,ch,ui⟩ := j.base.mobile_index m old mob
  have f := ch.index m j.base
  have cur := (f.walk m j.path).1
  have hit := cur.support m (actualRows_in j.back I ui)
  refine ⟨I,ch.reached j.base j.path,hit.resolve_left (fun h =>
    disjoint_left.mp (j.stage.tied.stable m).primary.disj (cur.sub h) own),?_⟩
  intro z zb now adj
  rw [j.base.index_rows m f j.path]
  exact mem_inter.mpr ⟨actualRows_in .refl I (j.base.mobile_full m f ui mob zb adj),now⟩

variable (w : Witness G (k.state.H \ D) J W)
include w

theorem protected_low_origin (hx : x ∈ protectedSet J W (protectedFours k.state J W))
    (ha : OffHigh J W (protectedFours k.state J W) a) (xa : J.Adj x a)
    (hu : u ∈ lowPart J 4 W) (xu : J.Adj x u)
    (out : ∀ Q ∈ protectedFours k.state J W, x ∈ Q → u ∉ Q) : u ∈ l.state.H := by
  obtain ⟨_,s⟩ := w.typeU_groups m j.stage.tied j.stage.declared
  have sep := j.start_separation m
  have uw := (mem_filter.mp hu).1
  have own := s.full.sub uw
  have ne : u ≠ a := fun e => disjoint_left.mp StaticCore.high_low (mem_filter.mpr ha.1) (e ▸ hu)
  apply (j.base.tied.filled u).resolve_left
  intro old
  obtain ⟨I,c,full,all⟩ := j.arrived_four m old own
  have f := c.index m j.stage
  rcases s.protected_cases sep hx ha xa with inactive | ⟨z,twin⟩
  · have other := s.inactive_other sep inactive ha xa uw xu ne (s.inactive_exterior inactive out)
    exact other.2.2.2 ⟨_,f.sub,f.four,full⟩
  have base := twin.stays m j.stage j.back
  have now := (mem_anchors.mp twin.hit).1
  have uz : u ≠ z := fun e => disjoint_right.mp s.stable.primary.disj own (e.symm ▸ now)
  have adj := ((twin.twins m).2 u xu.ne.symm uz).mp (w.edges xu)
  have zi := all z base now adj.symm
  have high := s.high (x := x) (mem_filter.mpr (protected_iff.mp hx).1)
  have eq := c.nonoverlap m (filter_subset ..) (high.four m s.stable.primary.flip)
    (not_disjoint_iff.mpr ⟨z,zi,twin.hit⟩)
  rw [eq] at full
  have mem : u ∈ highGroup G k.state.B x := mem_completions.mpr full
  rw [(s.same_as_twin hx ha xa twin).2.1] at mem
  exact ne (mem_singleton.mp ((mem_insert.mp mem).resolve_left xu.ne.symm))

theorem no_candidate_low {A N : Type*} {F : Slots.Restriction A N V}
    (fixed : ∀ {Q y n}, Q ∈ protectedFours k.state J W → y ∈ Q → y ∉ F.family.pool n)
    (ref : ∀ n, F.family.pool n ⊆ l.state.B) :
    Slots.NoCandidateLow F J W (protectedFours k.state J W) := by
  intro x a u hx ha xa hu xu n mem
  have out : ∀ Q ∈ protectedFours k.state J W, x ∈ Q → u ∉ Q :=
    fun _ h _ hit => fixed h hit mem
  exact disjoint_left.mp (j.base.tied.stable m).primary.disj (ref n mem)
    (j.protected_low_origin m w hx ha xa hu xu out)

end Joint
end BK9.V3.Partition
