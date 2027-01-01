import SinkTestPath
import LowComplement

/-! # A missed seat leaves a connected exterior in the witness -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.V3.Partition Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D Q C Y U H : Finset V} {v w x y z : V} {c d : V → ℕ}
variable {A B S T R : Finset V} {a : ℕ} {i u : V}
variable {W : Finset V} {J : SimpleGraph V} [DecidableRel J.Adj] {q : V}

namespace RowFrame
local notation "E" => ((Y \ Q) \ attached G D Q)
local notation "U₀" => (attached G D Q)
variable (p : RowFrame G D Q Y) (j : Witness G B J W) (sub : W ⊆ Y)
include p j sub

theorem fixed_full (k : x ∈ D) (h : x ∈ W) :
    degIn J W x = 4 ∧ anchors G Y x ⊆ anchors J W x := by
  have inc := (j.anchors_le x).trans (filter_subset_filter (G.Adj x) sub)
  have eq := eq_of_subset_of_card_le inc ((p.low _ k).trans (j.critical.min_degree h))
  exact ⟨le_antisymm ((card_le_card inc).trans (p.low _ k)) (j.critical.min_degree h),eq.ge⟩

theorem along_fixed (k : x ∈ U₀) (h : x ∈ W) (walk : Reach G D x y) :
    y ∈ (W ∩ (Q ∪ attached G D Q)) ∧ Reach J (W ∩ (Q ∪ attached G D Q)) x y := by
  induction walk with
  | refl => exact ⟨mem_inter.mpr ⟨h,mem_union_right _ k⟩,.refl⟩
  | @tail u v path e ih =>
    obtain ⟨xd,z,r,t⟩ := mem_filter.mp k
    have l := (p.fixed_full j sub (Reach.mem path xd) (mem_inter.mp ih.1).1).2
      (mem_anchors.mpr ⟨(mem_sdiff.mp (p.sub e.2)).1,e.1⟩)
    have m : v ∈ (W ∩ (Q ∪ attached G D Q)) := mem_inter.mpr ⟨(mem_anchors.mp l).1,
      mem_union_right _ (mem_filter.mpr ⟨e.2,z,r,t.trans (path.tail e)⟩)⟩
    exact ⟨m,ih.2.tail ⟨(mem_anchors.mp l).2,m⟩⟩

variable (kq : q ∈ Q) (out : q ∉ W)
include kq out

theorem seat_full (k : x ∈ Q) (h : x ∈ W) :
    degIn J W x = 4 ∧ anchors J W x = ((Q.erase q).erase x) ∪ anchors G D x := by
  have l := mem_erase.mpr ⟨show x ≠ q from fun e => out (e ▸ h),k⟩
  have inc : anchors J W x ⊆ ((Q.erase q).erase x) ∪ anchors G D x := by
    intro v r
    obtain ⟨t,e⟩ := mem_anchors.mp r
    by_cases a : v ∈ Q
    · exact mem_union_left _ (mem_erase.mpr ⟨e.ne.symm,mem_erase.mpr ⟨fun b => out (b ▸ t),a⟩⟩)
    exact mem_union_right _ ((p.ext _ k).le
      (mem_anchors.mpr ⟨mem_sdiff.mpr ⟨sub t,a⟩,j.edges e⟩))
  have n := card_union_le ((Q.erase q).erase x) (anchors G D x)
  rw [p.pair x k,card_erase_of_mem l,card_erase_of_mem kq,p.size] at n
  exact ⟨le_antisymm ((card_le_card inc).trans n) (j.critical.min_degree h),
    eq_of_subset_of_card_le inc (n.trans (j.critical.min_degree h))⟩

/-- The entire part of the witness outside the exterior is a connected
set of degree-four vertices. All surviving wings feed its complement. -/
theorem shore (meet : x ∈ Q) (here : x ∈ W) :
    ConnOn J (W \ (W ∩ (Q ∪ attached G D Q))) ∧ W \ (W ∩ (Q ∪ attached G D Q)) ⊆ E ∧
    ∀ i ∈ Q, i ≠ q → ∀ y ∈ E, 0 < degIn G (wing G D i) y → y ∈ W \ (W ∩ (Q ∪ attached G D Q)) := by
  have root : x ∈ (W ∩ (Q ∪ attached G D Q)) := mem_inter.mpr ⟨here,mem_union_left _ meet⟩
  have seat (i) (k : i ∈ Q) (n : i ≠ q) : i ∈ (W ∩ (Q ∪ attached G D Q)) ∧ Reach J (W ∩ (Q ∪ attached G D Q)) x i := by
    by_cases b : i = x
    · subst i
      exact ⟨root,.refl⟩
    have m := (p.seat_full j sub kq out meet here).2.ge
      (mem_union_left _ (mem_erase.mpr ⟨b,mem_erase.mpr ⟨n,k⟩⟩))
    have h : i ∈ (W ∩ (Q ∪ attached G D Q)) := mem_inter.mpr ⟨(mem_anchors.mp m).1,mem_union_left _ k⟩
    exact ⟨h,.single ⟨(mem_anchors.mp m).2,h⟩⟩
  have low : (W ∩ (Q ∪ attached G D Q)) ⊆ lowPart J 4 W := by
    intro v r
    obtain ⟨h,l⟩ := mem_inter.mp r
    refine mem_filter.mpr ⟨h,?_⟩
    rcases mem_union.mp l with a|a
    · exact (p.seat_full j sub kq out a h).1
    exact (p.fixed_full j sub (mem_filter.mp a).1 h).1
  have cn : ConnOn J (W ∩ (Q ∪ attached G D Q)) := by
    apply connOn_of_root root
    intro v m
    obtain ⟨h,l⟩ := mem_inter.mp m
    rcases mem_union.mp l with a|a
    · exact (seat v a (fun b => out (b ▸ h))).2
    obtain ⟨_,z,r,t⟩ := mem_filter.mp a
    obtain ⟨i,k,g⟩ := mem_biUnion.mp r
    obtain ⟨zd,e⟩ := mem_anchors.mp g
    obtain ⟨zl,path⟩ := p.along_fixed j sub a h (Reach.symm t zd)
    have b := (p.fixed_full j sub zd (mem_inter.mp zl).1).2 (mem_anchors.mpr ⟨p.row k,e.symm⟩)
    have n : i ≠ q := fun eq => out (eq ▸ (mem_anchors.mp b).1)
    exact ((seat i k n).2.tail ⟨(mem_anchors.mp b).2.symm,zl⟩).trans (Reach.symm path m)
  refine ⟨LowShore.complement_connected j.critical.crit low cn,?_,?_⟩
  · intro v m
    obtain ⟨h,n⟩ := mem_sdiff.mp m
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨sub h,fun l => n (mem_inter.mpr
      ⟨h,mem_union_left _ l⟩)⟩,fun l => n (mem_inter.mpr ⟨h,mem_union_right _ l⟩)⟩
  intro i k n y ye pos
  obtain ⟨v,l⟩ := card_pos.mp pos
  obtain ⟨u,e⟩ := mem_anchors.mp l
  obtain ⟨vd,z,g,t⟩ := mem_wing.mp u
  have zw := (p.seat_full j sub kq out k (mem_inter.mp (seat i k n).1).1).2.ge
    (mem_union_right _ g)
  have m := (p.along_fixed j sub (in_attached (mem_biUnion.mpr ⟨i,k,g⟩))
    (mem_anchors.mp zw).1 t).1
  obtain ⟨a,b⟩ := mem_sdiff.mp ye
  have h := (p.fixed_full j sub vd (mem_inter.mp m).1).2
    (mem_anchors.mpr ⟨(mem_sdiff.mp a).1,e.symm⟩)
  exact mem_sdiff.mpr ⟨(mem_anchors.mp h).1,fun r =>
    (mem_union.mp (mem_inter.mp r).2).elim (mem_sdiff.mp a).2 b⟩

end RowFrame
end ThreeEdges.Support.Policy
