import BlankPivot
import SinkFixedCut

/-! # The two cuts still work when the blank's edges come from different witnesses -/
namespace ThreeEdges.OneBlank
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition BK9.V3.Static GallaiForest
open ThreeEdges.Support.Policy
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj]
  {X Y U D S W A B Q T : Finset V} {x y u v z : V}
open ThreeEdges.SmallCuts

structure LightFour (G : SimpleGraph V) [DecidableRel G.Adj] (U D : Finset V) : Prop where
  sub : D ⊆ U
  four : D.card = 4
  cl : CliqueOn G D
  light : ∀ z ∈ D, degIn G U z ≤ 4

section
omit [Fintype V]
variable (f : LightFour G U D) (j : Witness G U J W)
include f j

theorem LightFour.full (k : v ∈ D) (i : v ∈ W) :
    degIn J W v = 4 ∧ anchors G U v ⊆ anchors J W v := by
  have inc := (j.anchors_le v).trans (filter_subset_filter _ j.sub)
  exact ⟨le_antisymm ((card_le_card inc).trans (f.light _ k)) (j.critical.min_degree i),
    (eq_of_subset_of_card_le inc ((f.light _ k).trans (j.critical.min_degree i))).ge⟩

theorem LightFour.inside (hit : v ∈ D) (k : v ∈ W) : D ⊆ W := by
  intro u h
  by_cases n : v = u
  · exact n ▸ k
  exact (mem_anchors.mp ((f.full j hit k).2
    (mem_anchors.mpr ⟨f.sub h,f.cl _ hit _ h n⟩))).1

theorem LightFour.connected (cap : ∀ v ∈ U, degIn G U v ≤ 5) (i : x ∈ W) (o : x ∉ D) :
    ConnOn J ((W \ D).erase x) := by
  by_cases hit : Disjoint D W
  · rw [sdiff_eq_self_of_disjoint hit.symm]
    exact j.critical.two_connected.2 _ i
  obtain ⟨v,k,l⟩ := not_disjoint_iff.mp hit
  have sub := f.inside j k l
  have low : D ⊆ lowPart J 4 W := fun _ h =>
    mem_filter.mpr ⟨sub h,(f.full j h (sub h)).1⟩
  have cl : CliqueOn J D := fun _ a _ b n =>
    (mem_anchors.mp ((f.full j a (sub a)).2
      (mem_anchors.mpr ⟨f.sub b,f.cl _ a _ b n⟩))).2
  exact (LowShore.four_complement j.critical low cl f.four fun u h =>
    (card_le_card (j.anchors_le u)).trans ((degIn_mono j.sub _).trans (cap _ (j.sub h)))).2 _
      (mem_sdiff.mpr ⟨i,o⟩)

end

theorem LightFour.off (f : LightFour G U D) (p : Pivot G U x) : x ∉ D := fun i =>
  (show ¬ (5 : ℕ) ≤ 4 by decide) (p.five.ge.trans (f.light _ i))

variable (p : Pivot G U x) (f : LightFour G U D) (free : Free G U)

include p f free in
theorem Pivot.overlap {L : SimpleGraph V} [DecidableRel L.Adj]
    (j : Witness G U J W) (l : Witness G U L T) :
    ∃ v ∈ (W \ D).erase x, v ∈ (T \ D).erase x := by
  obtain ⟨v,k⟩ := card_pos.mp ((show 0 < 3 by decide).trans_le (p.common j l))
  obtain ⟨a,b⟩ := mem_inter.mp k
  obtain ⟨w,e⟩ := mem_anchors.mp a
  have t := (mem_anchors.mp b).1
  by_cases d : v ∈ D
  · have miss : ∃ z ∈ D, ¬G.Adj x z := by
      by_contra! all
      have cl := extend_clique f.cl all
      exact free _ (insert_subset (mem_filter.mp p.here).1 f.sub)
        ⟨fun _ i _ h n => cl _ i _ h n,by rw [card_insert_of_notMem (f.off p),f.four]⟩
    obtain ⟨z,zd,n⟩ := miss
    have zw := f.inside j d w zd
    have zt := f.inside l d t zd
    have small := f.cl.degIn_add_one zd
    rw [f.four] at small
    have big := (j.critical.min_degree zw).trans
      ((card_le_card (j.anchors_le z)).trans (degIn_mono j.sub _))
    obtain ⟨r,h,o⟩ := exists_mem_notMem_of_card_lt_card
      (show (anchors G D z).card < (anchors G U z).card from
        show degIn G D z < degIn G U z by omega)
    have g := (mem_anchors.mp h).2
    have rx : r ≠ x := by rintro rfl; exact n g.symm
    have rd : r ∉ D := fun h => o (mem_anchors.mpr ⟨h,g⟩)
    exact ⟨r,mem_erase.mpr ⟨rx,mem_sdiff.mpr
      ⟨(mem_anchors.mp ((f.full j zd zw).2 h)).1,rd⟩⟩,
      mem_erase.mpr ⟨rx,mem_sdiff.mpr ⟨(mem_anchors.mp ((f.full l zd zt).2 h)).1,rd⟩⟩⟩
  exact ⟨v,mem_erase.mpr ⟨e.ne.symm,mem_sdiff.mpr ⟨w,d⟩⟩,
    mem_erase.mpr ⟨e.ne.symm,mem_sdiff.mpr ⟨t,d⟩⟩⟩

include p f free in
theorem Pivot.off_four (cap : ∀ v ∈ U, degIn G U v ≤ 5) :
    Together G ((U \ D).erase x) x 0 := by
  let H := (U \ D).erase x
  let R := H.filter fun a => ∃ L T, Witness G U L T ∧ a ∈ T
  have through {J : SimpleGraph V} [DecidableRel J.Adj] {W : Finset V} {a b : V} (j : Witness G U J W)
      (i : a ∈ (W \ D).erase x) (k : b ∈ (W \ D).erase x) : Reach G R a b := by
    have path := f.connected j cap (p.mem j) (f.off p) _ i _ k
    clear k
    induction path with
    | refl => exact .refl
    | tail _ e ih =>
      obtain ⟨n,r⟩ := mem_erase.mp e.2
      obtain ⟨w,o⟩ := mem_sdiff.mp r
      exact ih.tail ⟨j.edges e.1,mem_filter.mpr
        ⟨mem_erase.mpr ⟨n,mem_sdiff.mpr ⟨j.sub w,o⟩⟩,J,W,j,w⟩⟩
  have cn : ConnOn G R := by
    intro u i v k
    obtain ⟨a,J,W,j,h⟩ := mem_filter.mp i
    obtain ⟨b,L,T,l,t⟩ := mem_filter.mp k
    let _ := Classical.decRel J.Adj
    let _ := Classical.decRel L.Adj
    obtain ⟨z,m,n⟩ := p.overlap f free j l
    have inside {v : V} {Z : Finset V} (a : v ∈ H) (b : v ∈ Z) : v ∈ (Z \ D).erase x :=
      mem_erase.mpr ⟨(mem_erase.mp a).1,mem_sdiff.mpr ⟨b,(mem_sdiff.mp (mem_of_mem_erase a)).2⟩⟩
    exact (through j (inside a h) m).trans (through l n (inside b t))
  apply linked_zero cn le_rfl (filter_subset ..)
  intro u h
  obtain ⟨k,e⟩ := mem_anchors.mp h
  exact mem_filter.mpr ⟨k,p.hit (mem_sdiff.mp (mem_of_mem_erase k)).1 e⟩

#print axioms Pivot.off_four
end ThreeEdges.OneBlank
