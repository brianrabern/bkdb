import CommonBlank
import SmallCutWalk
import BlockSeparation

/-! # A common blank with five covered edges -/
namespace ThreeEdges.OneBlank
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition BK9.V3.Static GallaiForest
open ThreeEdges.Support.Policy
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj]
  {X Y U D S W A B Q T : Finset V} {x y u v z : V}
open ThreeEdges.SmallCuts

section

structure Pivot (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (x : V) : Prop where
  here : x ∈ places G U
  five : degIn G U x = 5
  cover : anchors G U x ⊆ used G U x

variable (p : Pivot G U x)
include p

omit [DecidableRel J.Adj] in
theorem Pivot.mem (j : Witness G U J W) : x ∈ W :=
  places_sub j.critical.bad j.edges j.sub p.here

theorem Pivot.hit (i : u ∈ U) (e : G.Adj x u) :
    ∃ L T, Witness G U L T ∧ u ∈ T := by
  obtain ⟨_,L,T,j,_,k,_⟩ := mem_filter.mp (p.cover (mem_anchors.mpr ⟨i,e⟩))
  exact ⟨L,T,j,k⟩

theorem Pivot.common {L : SimpleGraph V} [DecidableRel L.Adj]
    (j : Witness G U J W) (l : Witness G U L T) :
    3 ≤ (anchors J W x ∩ anchors L T x).card := by
  have a := card_union_add_card_inter (anchors J W x) (anchors L T x)
  have b := card_le_card (union_subset ((j.anchors_le x).trans (filter_subset_filter _ j.sub))
    ((l.anchors_le x).trans (filter_subset_filter _ l.sub)))
  have m : 4 ≤ (anchors J W x).card := j.critical.min_degree (p.mem j)
  have n : 4 ≤ (anchors L T x).card := l.critical.min_degree (p.mem l)
  have : (U.filter (G.Adj x)).card = 5 := p.five
  omega

omit p [Fintype V] in
theorem shore (j : Witness G U J W) (k : x ∈ W)
    (_sub : A ⊆ U.erase x) (few : crossing G A (U.erase x \ A) ≤ 1)
    (i : u ∈ W.erase x) (l : u ∈ A) (cap : degIn G U x ≤ 5) :
    W.erase x ⊆ A := by
  intro z h
  by_contra n
  have a := j.critical.erase_cut k (((card_le_card (j.anchors_le x)).trans
    (degIn_mono j.sub _)).trans cap)
    (union_sdiff_of_subset (inter_subset_right (s₁ := A) (s₂ := W.erase x))).symm
    disjoint_sdiff ⟨u,mem_inter.mpr ⟨l,i⟩⟩
    ⟨z,mem_sdiff.mpr ⟨h,fun e => n (mem_inter.mp e).1⟩⟩
  have b : cutEdges J (A ∩ W.erase x) (W.erase x \ (A ∩ W.erase x)) ⊆
      cutEdges G A (U.erase x \ A) := by
    intro e g
    obtain ⟨a,b,c⟩ := mem_cutEdges.mp g
    obtain ⟨d,f⟩ := mem_sdiff.mp b
    exact mem_cutEdges.mpr ⟨(mem_inter.mp a).1,mem_sdiff.mpr
      ⟨erase_subset_erase x j.sub d,fun r => f (mem_inter.mpr ⟨r,d⟩)⟩,j.edges c⟩
  rw [← card_cutEdges] at a few
  exact (show ¬ (2 : ℕ) ≤ 1 by decide) ((a.trans (card_le_card b)).trans few)

theorem Pivot.bridges : Together G (U.erase x) x 1 := by
  intro A sub few
  by_contra n
  obtain ⟨u,i,e⟩ := degIn_pos_iff.mp (show 0 < degIn G A x by omega)
  obtain ⟨v,l,f⟩ := degIn_pos_iff.mp (show 0 < degIn G (U.erase x \ A) x by omega)
  obtain ⟨J,W,j,h⟩ := p.hit (mem_of_mem_erase (sub i)) e
  obtain ⟨L,T,t,k⟩ := p.hit (mem_of_mem_erase (mem_sdiff.mp l).1) f
  let _ := Classical.decRel J.Adj
  let _ := Classical.decRel L.Adj
  obtain ⟨z,q⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) (p.common j t))
  obtain ⟨a,b⟩ := mem_inter.mp q
  have r := shore j (p.mem j) sub few (mem_erase.mpr ⟨e.ne.symm,h⟩) i p.five.le
    (mem_erase.mpr ⟨(mem_anchors.mp a).2.ne.symm,(mem_anchors.mp a).1⟩)
  exact (mem_sdiff.mp l).2 (shore t (p.mem t) sub few
    (mem_erase.mpr ⟨(mem_anchors.mp b).2.ne.symm,(mem_anchors.mp b).1⟩) r p.five.le
    (mem_erase.mpr ⟨f.ne.symm,k⟩))

end

theorem Best.pivot (p : Best G X Y x) (m : Reverse.Minimum G)
    (free : Free G (insert x X)) :
    ∃ v, Pivot G (insert x X) v ∧ Best G ((insert x X).erase v) Y v := by
  have big : ∃ v ∈ places G (insert x X), 5 ≤ (used G (insert x X) v).card := by
    by_contra! no
    exact free _ (filter_subset ..) (four_used (p.bad m) (here p.toPair)
      fun v k => Nat.le_of_lt_succ (no v k))
  obtain ⟨v,k,b⟩ := big
  have inc := used_sub G (insert x X) v
  have hi := p.cap m (mem_filter.mp k).1
  have eq := eq_of_subset_of_card_le inc (hi.trans b)
  have d := le_antisymm hi (b.trans (card_le_card inc))
  have five := p.cap m (mem_insert_self x X)
  simp only [degIn,anchors,filter_insert,SimpleGraph.irrefl,↓reduceIte] at five
  exact ⟨v,⟨k,d,eq.ge⟩,(p.compare k).2 (five.trans d.ge)⟩

#print axioms Best.pivot
#print axioms Pivot.bridges
end ThreeEdges.OneBlank
