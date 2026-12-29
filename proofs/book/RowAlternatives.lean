import RowClosure
import BlankExits

/-! # The stationary clique and the entire pool of replacements -/
namespace ThreeEdges
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition Relation Palette
namespace Palette
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {Z R I S : Finset V} {c : V → ℕ}

/-- A clique whose stationary members R are coloured, with a family I
of individually impossible additions. The degree bound is only on
contacts outside the clique. -/
structure Alternatives (G : SimpleGraph V) [DecidableRel G.Adj] (R I Z : Finset V) : Prop where
  clique : CliqueOn G (R ∪ I)
  present : I.Nonempty
  bound : ∀ v ∈ R ∪ I, R.card + degIn G Z v ≤ 5
  bad : ∀ i ∈ I, ¬ ColOn G (insert i (R ∪ Z)) 4

namespace Alternatives
variable (a : Alternatives G R I Z)
include a

private theorem enough (v) (h : v ∈ R ∪ I) :
    R.card ≤ (available G Z 4 v c).card + 1 := by
  have := a.bound v h
  have : 4 ≤ (available G Z 4 v c).card + degIn G Z v := slots
  omega

/-- All options and all but at most one incumbent have a common
palette. If one is omitted, the lists inside the block coincide. -/
theorem block (pc : Paint G (R ∪ Z) 4 c) :
    ∃ T ⊆ R, R.card ≤ T.card + 1 ∧
      (∀ v ∈ T ∪ I, available G Z 4 v c ⊆ T.image c) ∧
      (T ≠ R → ∀ v ∈ T ∪ I, available G Z 4 v c = T.image c) := by
  have inj : Set.InjOn c ↑R := by
    intro v hv u hu e
    exact by_contra fun ne => pc.2 v (mem_union_left _ hv) u (mem_union_left _ hu)
      (a.clique v (mem_union_left _ hv) u (mem_union_left _ hu) ne) e
  obtain ⟨T,tr,k⟩ := common_block pc inj a.bad
  obtain ⟨i,h⟩ := a.present
  have lower := a.enough (c := c) i (mem_union_right _ h)
  have le := (card_le_card (k i (mem_union_right _ h))).trans card_image_le
  refine ⟨T,tr,by omega,k,?_⟩
  intro ne v hv
  have small : T.card < R.card := lt_of_not_ge fun le => ne (eq_of_subset_of_card_le tr le)
  have := a.enough (c := c) v ((union_subset_union tr Subset.rfl) hv)
  have : (T.image c).card ≤ T.card := card_image_le
  exact eq_of_subset_of_card_le (k v hv) (by omega)

omit a in
private theorem chosen (pc : Paint G (S ∪ Z) 4 c) (cl : CliqueOn G S) :
    Set.InjOn c ↑S ∧ ∀ v ∈ S, c v ∈ available G Z 4 v c := by
  refine ⟨fun v h u k eq => by_contra fun ne =>
    pc.2 v (mem_union_left _ h) u (mem_union_left _ k) (cl v h u k ne) eq,?_⟩
  intro v h
  refine mem_sdiff.mpr ⟨mem_range.mpr (pc.1 _ (mem_union_left _ h)),?_⟩
  intro hit
  obtain ⟨u,k,e⟩ := mem_image.mp hit
  exact pc.2 v (mem_union_left _ h) u (mem_union_right _ (mem_anchors.mp k).1)
    (mem_anchors.mp k).2 e.symm

/-- A gain, even by a completely different selection and an arbitrary
recolouring, requires identical minimum lists at every incumbent. -/
theorem gain (sub : S ⊆ R ∪ I) (big : R.card < S.card) (pc : Paint G (S ∪ Z) 4 c) :
    ∃ C : Finset ℕ, C.card + 1 = R.card ∧
      ∀ v ∈ R, available G Z 4 v c = C ∧ R.card + degIn G Z v = 5 := by
  have ext : Paint G Z 4 c := ⟨fun _ h => pc.1 _ (mem_union_right _ h),
    fun _ h _ k => pc.2 _ (mem_union_right _ h) _ (mem_union_right _ k)⟩
  obtain ⟨inj,ok⟩ := chosen pc (fun v h u k => a.clique v (sub h) u (sub k))
  obtain ⟨C,size,eq⟩ := pinned (L := fun v => available G Z 4 v c)
    (fun v h => a.enough v (mem_union_left _ h))
    (more_forces_shortage ext a.bad sub big inj ok)
  refine ⟨C,size,fun v h => ⟨eq v h,?_⟩⟩
  have le := a.bound v (mem_union_left _ h)
  have t : 4 ≤ (available G Z 4 v c).card + degIn G Z v := slots
  rw [eq v h] at t
  omega

/-- Any exterior colouring compatible with R has rank exactly |R|
on all the options combined. -/
theorem rank (pc : Paint G (R ∪ Z) 4 c) (sub : S ⊆ R ∪ I) {d : V → ℕ}
    (alt : Paint G (S ∪ Z) 4 d) (same : ∀ v ∈ Z, d v = c v) : S.card ≤ R.card := by
  obtain ⟨T,tr,_,k,_⟩ := a.block pc
  obtain ⟨inj,ok⟩ := chosen alt (fun v h u l => a.clique v (sub h) u (sub l))
  refine joint_bound (L := fun v => available G Z 4 v c) tr k sub inj ?_
  intro v h
  have e : (anchors G Z v).image d = (anchors G Z v).image c :=
    image_congr fun i hi => same i (mem_anchors.mp hi).1
  simpa only [available,e] using ok v h

end Alternatives
end Palette
end ThreeEdges
