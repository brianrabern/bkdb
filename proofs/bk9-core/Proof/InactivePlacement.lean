import InactiveReachable
import Partition.MovingSite
import ThreeTipsMoving

/-! The carrier of every index is a clique. At a small activation only
one H vertex other than the activating high can belong to the carrier. -/
namespace BK9.V3.Partition
open Finset Static HighLabels Relation
variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj] {W D I Q : Finset V}
  {P : Finset (Finset V)} {x y u v a b c : V}

namespace MovingSystem
variable (A : MovingSystem G) {s t : A.State} {i h : A.Node}


theorem large_carrier (big : ∃ x ∈ A.ref.rows i.val, Large G x) :
    CompleteClass G (A.carrier i) ∧ G.IsNClique 7 (A.carrier i) := by
  obtain ⟨s,J,d,W,x,w,mv,eq⟩ := A.use_at i
  have j := A.at_state s
  have large := (j.pool_large_iff A.min w mv eq).mp big
  obtain ⟨X,_,c,seven,_,_,_,_,_,_,hg,_,_⟩ := j.moving_seven A.min
    (j.witness_descent A.min w) mv large
  have mem : x ∈ highGroup G s.val.state.B x := mem_highGroup ..
  rw [hg] at mem
  unfold carrier
  rw [j.carrier_seven A.min w mv eq c (mem_inter.mp mem).1]
  exact ⟨c,seven⟩

theorem carrier_clique (i : A.Node) : CliqueOn G (A.carrier i) := by
  obtain ⟨s,J,d,W,x,w,mv,eq⟩ := A.use_at i
  have j := A.at_state s
  have hx : A.moving s x := ⟨J,d,W,w,mv⟩
  have xi : x ∈ A.pool i := j.moving_member A.min w mv eq
  by_cases big : Large G x
  · exact (A.large_carrier ((j.pool_large_iff A.min w mv eq).mpr big)).1.clique
  have count := card_sdiff_add_card_inter (A.carrier i) (A.H s)
  rw [A.carrier_four,(A.four s i).four.card_eq] at count
  have bound : (A.carrier i).card ≤ 6 :=
    j.carrier_small A.min (j.witness_descent A.min w) mv eq big
  have see (u) (hu : u ∈ A.carrier i) (v) (hv : v ∈ A.carrier i)
      (ne : u ≠ v) (out : v ∉ A.H s) : G.Adj u v := by
    have vr := A.carrier_four s i ▸ (mem_sdiff.mpr ⟨hv,out⟩ : v ∈ A.carrier i \ A.H s)
    rw [A.carrier_at s i] at hu
    rcases (mem_movingCarrier.mp hu).1 with ur | full
    · exact (A.four s i).four.isClique ur vr ne
    exact full v vr
  intro u hu v hv ne
  by_cases vh : v ∈ A.H s
  case neg => exact see u hu v hv ne vh
  by_cases uh : u ∈ A.H s
  case neg => exact (see v hv u hu ne.symm uh).symm
  by_cases xu : x = u
  · subst u
    exact A.touch hx xi hv vh ne
  by_cases xv : x = v
  · subst v
    exact (A.touch hx xi hu uh ne.symm).symm
  have sub : ({x,u,v} : Finset V) ⊆ A.carrier i ∩ A.H s :=
    insert_subset (mem_inter.mpr ⟨A.pool_carrier i xi,(mem_sdiff.mp (A.moving_mem hx)).1⟩)
      (insert_subset (mem_inter.mpr ⟨hu,uh⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hv,vh⟩)))
  have le := card_le_card sub
  rw [card_eq_three.mpr ⟨x,u,v,xu,xv,ne,rfl⟩] at le
  omega

theorem protected_low (o : A.occurs s J W P) (hx : x ∈ protectedSet J W P)
    (ha : OffHigh J W P a) (hb : OffHigh J W P b)
    (xa : J.Adj x a) (ab : J.Adj a b) (hu : u ∈ lowPart J 4 W) (xu : J.Adj x u)
    (i : A.Node) : u ∉ A.carrier i := by
  obtain ⟨w,rfl⟩ := A.occurs_iff.mp o
  intro hit
  apply (A.at_state s).protected_low_carrier A.min w hx ha hb xa ab hu xu _ (A.ref_four i) hit
  intro Q h _
  obtain ⟨z,v,lab⟩ := (mem_protectedFours.mp h).1
  exact A.carrier_off s hit z Q v lab

theorem low_cap (o : A.occurs s J W P) (hu : u ∈ lowPart J 4 W)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ha : OffHigh J W P a) (hb : OffHigh J W P b) (hc : OffHigh J W P c)
    (ua : J.Adj u a) (ub : J.Adj u b) (uc : J.Adj u c) :
    ∃ x ∈ ({a,b,c} : Finset V), ∃ i : A.Node, x ∈ A.pool i ∧ u ∈ A.carrier i := by
  obtain ⟨w,rfl⟩ := A.occurs_iff.mp o
  obtain ⟨x,xm,mv,I,eq,xi,ui⟩ :=
    (A.at_state s).moving_carrier_hit A.min w hu ab ac bc ha hb hc ua ub uc
  exact ⟨x,xm,⟨I,s,x,⟨J,_,W,w,mv⟩,eq⟩,xi,ui⟩

end MovingSystem
end BK9.V3.Partition
