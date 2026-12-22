import ThreeTipsFamily
import WitnessEight
import WitnessLabels
import RestorePairs

/-! XII §4. All recorded H labels containing a witness high. This collection is
independent of the choice of inactive subset and all the other VIII estimates. -/
namespace BK9.V3.Partition
open Finset Static HighLabels
variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj] {W D U Q R : Finset V}
  {T : V → Finset V} {x y z u v a b i : V} {p q : Position V}

/-- The labels on H containing at least one high of J on its own support W. -/
noncomputable def protectedFours (q : Position V) (J : SimpleGraph V)
    [DecidableRel J.Adj] (W : Finset V) : Finset (Finset V) := by
  classical
  exact (univ.biUnion fun i => (q.right i).toFinset.image Prod.fst).filter
    fun Q => ∃ x ∈ Q, x ∈ highs J W

theorem mem_protectedFours :
    Q ∈ protectedFours q J W ↔ (∃ i z, q.right i = some (Q,z)) ∧ ∃ x ∈ Q, x ∈ highs J W := by
  classical
  rw [protectedFours,mem_filter,mem_biUnion]
  apply and_congr_left'
  constructor
  · rintro ⟨i,_,h⟩
    obtain ⟨⟨R,z⟩,k,e⟩ := mem_image.mp h
    change R = Q at e
    subst R
    exact ⟨i,z,by simpa using k⟩
  rintro ⟨i,z,h⟩
  exact ⟨i,mem_univ _,mem_image.mpr ⟨(Q,z),by simp [h],rfl⟩⟩

theorem off_high_iff :
    OffHigh J W (protectedFours q J W) x ↔ HighAt J W x ∧ Off q.right x := by
  constructor
  · rintro ⟨h,k⟩
    exact ⟨h,fun i R z l xr => k R (mem_protectedFours.mpr ⟨⟨i,z,l⟩,x,xr,mem_filter.mpr h⟩) xr⟩
  rintro ⟨h,k⟩
  refine ⟨h,?_⟩
  intro R hr
  obtain ⟨i,z,l⟩ := (mem_protectedFours.mp hr).1
  exact k _ _ _ l

theorem protected_iff :
    x ∈ protectedSet J W (protectedFours q J W) ↔ HighAt J W x ∧ ¬Off q.right x := by
  rw [mem_protected]
  constructor
  · rintro ⟨h,R,hr,xr⟩
    obtain ⟨i,z,l⟩ := (mem_protectedFours.mp hr).1
    exact ⟨h,fun k => k _ _ _ l xr⟩
  rintro ⟨h,k⟩
  unfold Off at k
  push Not at k
  obtain ⟨i,R,z,l,xr⟩ := k
  exact ⟨h,R,mem_protectedFours.mpr ⟨⟨i,z,l⟩,x,xr,mem_filter.mpr h⟩,xr⟩

/-- Only the off-label part of VIII separation is needed for the square condition. -/
def OffSeparation (G J : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel J.Adj]
    (q : Position V) (W : Finset V) : Prop :=
  ∀ x ∈ highs J W, ∀ y ∈ highs J W, Off q.right x → Off q.right y →
    J.Adj x y → anchors G q.B x = anchors G q.B y

namespace Witness
variable (w : Witness G (q.H \ D) J W) (m : Reverse.Minimum G) (t : Tied G p q)
include w m t

theorem protected_facts (h : Q ∈ protectedFours q J W) :
    (Q ⊆ W ∧ Q.card = 4 ∧ CliqueOn J Q) ∧
    ∃ x ∈ Q, x ∈ highs J W ∧ ∀ y ∈ Q, y ∈ highs J W → y = x := by
  obtain ⟨⟨i,z,l⟩,x,xq,hx⟩ := mem_protectedFours.mp h
  obtain ⟨hw,d⟩ := mem_filter.mp hx
  obtain ⟨sub,low,cl⟩ := (w.enlarge sdiff_subset).protected_mates m t hw d.ge l xq
  refine ⟨⟨sub,((t.stable m).right.label _ _ _ l).four.card_eq,cl⟩,x,xq,hx,?_⟩
  intro y yq hy
  by_contra ne
  exact disjoint_left.mp StaticCore.high_low hy (low (mem_erase.mpr ⟨ne,yq⟩))

theorem high_labels (sep : OffSeparation G J q W) :
    HighLabels J W (protectedFours q J W) := by
  have full : Witness G q.H J W := w.enlarge sdiff_subset
  let F := highGroup G q.B
  have same (x) (hx : x ∈ highs J W) (y) (hy : y ∈ highs J W)
      (u) (ux : u ∈ F x) (uy : u ∈ F y) : F x = F y := by
    obtain ⟨xw,dx⟩ := mem_filter.mp hx
    obtain ⟨yw,dy⟩ := mem_filter.mp hy
    have hi : High G q.H y := ⟨J,W,full,yw,_,dy.ge⟩
    exact congrArg (completions G) (full.group_overlap m t xw dx.ge hi ux uy)
  refine HighLabels.of_groups (D := (highs J W).image F)
    (fun _ h => (w.protected_facts m t h).1) ?_ (fun _ h => (w.protected_facts m t h).2) ?_ ?_ ?_
  · intro Q h R k ne
    obtain ⟨i,z,lab⟩ := (mem_protectedFours.mp h).1
    obtain ⟨j,u,other⟩ := (mem_protectedFours.mp k).1
    apply (t.stable m).right.apart _ _ _ _ _ _ lab other
    rintro rfl
    rw [lab] at other
    exact ne (Prod.mk.inj (Option.some.inj other)).1
  · intro Q h R k ne
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp k
    exact disjoint_left.mpr fun u a b => ne (same x hx y hy u a b)
  · intro Q h y yq hy v vq diff
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    rw [same _ hx _ hy _ yq (mem_highGroup ..)] at vq
    obtain ⟨yw,dy⟩ := mem_filter.mp hy
    exact (full.completion_group m t yw dy.ge).2.2 v vq diff
  intro x hx y hy ox oy e
  have ax := (off_high_iff.mp (show OffHigh J W (protectedFours q J W) x from
    ⟨mem_filter.mp hx,ox⟩)).2
  have ay := (off_high_iff.mp (show OffHigh J W (protectedFours q J W) y from
    ⟨mem_filter.mp hy,oy⟩)).2
  refine mem_group.mpr ⟨F x,mem_image_of_mem F hx,mem_highGroup ..,?_⟩
  change y ∈ highGroup G q.B x
  rw [highGroup,sep _ hx _ hy ax ay e]
  exact mem_highGroup ..

theorem squares (sep : OffSeparation G J q W) : SquareCovered J W :=
  (w.high_labels m t sep).covered

end Witness

namespace WitnessGroups
variable (s : WitnessGroups G J p q D W U T)
include s

theorem inactive_protected : U ⊆ protectedSet J W (protectedFours q J W) := by
  intro x hx
  obtain ⟨_,i,z,h⟩ := s.labelled x hx
  exact protected_iff.mpr ⟨mem_filter.mp (s.inactive hx),fun k => k _ _ _ h (mem_insert_self ..)⟩

theorem off_active (hx : OffHigh J W (protectedFours q J W) x) : x ∈ Inactive.active J W U :=
  mem_sdiff.mpr ⟨mem_filter.mpr hx.1,fun k => by
    obtain ⟨_,Q,h,xq⟩ := mem_protected.mp (s.inactive_protected k)
    exact hx.2 Q h xq⟩

theorem off_separation (bounds : GroupBounds G J p q D W U) : OffSeparation G J q W :=
  fun _ h _ k a b => bounds.separate _ (s.off_active (off_high_iff.mpr ⟨mem_filter.mp h,a⟩))
    _ (s.off_active (off_high_iff.mpr ⟨mem_filter.mp k,b⟩))

theorem high_labels (bounds : GroupBounds G J p q D W U) :
    HighLabels J W (protectedFours q J W) :=
  s.witness.high_labels s.min s.tied (s.off_separation bounds)

end WitnessGroups
end BK9.V3.Partition
