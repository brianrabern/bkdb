import SinkCharge
import BoundaryRelay

/-! # Remove the entire fixed components attached to a stalled row -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.V3.Partition Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D Q C Y U H : Finset V} {v w x y z : V} {c d : V → ℕ}

noncomputable def attached (G : SimpleGraph V) [DecidableRel G.Adj] (D Q : Finset V) :=
  D.filter fun v => ∃ z ∈ Q.biUnion (anchors G D), Reach G D z v

theorem in_attached (k : z ∈ Q.biUnion (anchors G D)) : z ∈ attached G D Q := by
  obtain ⟨x,_,j⟩ := mem_biUnion.mp k
  exact mem_filter.mpr ⟨(mem_anchors.mp j).1,z,k,.refl⟩

theorem Component.attached_sub (p : Component G D C) (zc : z ∈ C)
    (k : z ∈ Q.biUnion (anchors G D)) : C ⊆ attached G D Q :=
  fun _ l => mem_filter.mpr ⟨p.sub l,z,k,Reach.mono (p.conn _ zc _ l) p.sub⟩

/-- Everything that has to hold at the position being tested.
The separation may have been proved at a different position. -/
structure RowFrame (G : SimpleGraph V) [DecidableRel G.Adj] (D Q Y : Finset V) : Prop where
  sub : D ⊆ Y \ Q
  row : Q ⊆ Y
  size : Q.card = 4
  low : ∀ v ∈ D, degIn G Y v ≤ 4
  pair : ∀ x ∈ Q, (anchors G D x).card = 2
  ext : ∀ x ∈ Q, anchors G (Y \ Q) x = anchors G D x
  dis : (Q : Set V).PairwiseDisjoint (anchors G D)
  sep : ∀ z ∈ Q.biUnion (anchors G D), ∀ w ∈ Q.biUnion (anchors G D), Reach G D z w → w = z
  pal : ∀ c, FourOn G (Y \ Q) c → ∀ x ∈ Q, ∀ y ∈ Q,
    (anchors G D x).image c = (anchors G D y).image c

namespace RowFrame
variable (p : RowFrame G D Q Y)
include p

theorem extend (col : FourOn G ((Y \ Q) \ attached G D Q) c) :
    ∃ d, FourOn G (Y \ Q) d ∧ ∀ v ∈ (Y \ Q) \ attached G D Q, d v = c v := by
  let T := attached G D Q
  have td : T ⊆ D := filter_subset ..
  have sub := td.trans p.sub
  have l (v) (j : v ∈ T) : degIn G T v ≤ (residual G (Y \ Q) T c v).card :=
    card_left sub c (((degIn_mono sdiff_subset v).trans (p.low _ (td j))).trans (card_range _).ge)
  apply ThreeEdges.Boundary.finish_piece col
  apply listCol_of_reach_surplus T _ l
  intro v k
  obtain ⟨_,z,h,walk⟩ := mem_filter.mp k
  have zt : z ∈ T := in_attached h
  obtain ⟨C,g,zc⟩ := component_exists G (td zt)
  have ct := Component.attached_sub g zc h
  refine ⟨z,zt,?_,Reach.mono (g.conn _ (g.contains zc walk) _ zc) ct⟩
  obtain ⟨x,q,n⟩ := mem_biUnion.mp h
  have hs : Y \ Q ⊆ Y.erase x := fun _ j => mem_erase.mpr
    ⟨fun e => (mem_sdiff.mp j).2 (e.symm ▸ q),(mem_sdiff.mp j).1⟩
  have a := le_card_sdiff ((anchors G ((Y \ Q) \ T) z).image c) (range 4)
  have b := card_image_le (f := c) (s := anchors G ((Y \ Q) \ T) z)
  have e := degIn_union (G := G) (disjoint_sdiff (s := T) (t := Y \ Q)) z
  rw [union_sdiff_of_subset sub] at e
  have lt := lt_of_le_of_lt (degIn_mono hs z)
    (lt_of_lt_of_le (degIn_erase_lt (p.row q) (mem_anchors.mp n).2.symm) (p.low _ (td zt)))
  rw [card_range] at a
  change _ < (range 4 \ (anchors G ((Y \ Q) \ T) z).image c).card
  change _ ≤ degIn G ((Y \ Q) \ T) z at b
  omega

/-- A two-element multiset is determined by its support and one entry. -/
theorem rigid (col : FourOn G (Y \ Q) c) (paint : FourOn G (Y \ Q) d)
    (k : z ∈ Q.biUnion (anchors G D))
    (same : ∀ w ∈ Q.biUnion (anchors G D), w ≠ z → c w = d w) : c z = d z := by
  obtain ⟨x,h,j⟩ := mem_biUnion.mp k
  obtain ⟨y,l,n⟩ := exists_mem_ne (show 1 < Q.card by rw [p.size]; decide) x
  have eq : (anchors G D x).image c = (anchors G D x).image d := by
    rw [p.pal c col x h y l,p.pal d paint x h y l]
    exact image_congr fun w i => same _ (mem_biUnion.mpr ⟨y,l,i⟩)
      (fun e => Finset.disjoint_left.mp (p.dis l h n) i (e.symm ▸ j))
  obtain ⟨u,r,a⟩ := mem_image.mp (eq.le (mem_image_of_mem c j))
  obtain ⟨v,s,b⟩ := mem_image.mp (eq.ge (mem_image_of_mem d j))
  by_contra ne
  have un : u ≠ z := fun e => ne (e ▸ a.symm : c z = d z)
  have vn : v ≠ z := fun e => ne (e ▸ b : c z = d z)
  have e : u = v := by
    have g := card_erase_of_mem j
    rw [p.pair _ h] at g
    exact card_le_one.mp (by omega : ((anchors G D x).erase z).card ≤ 1)
      _ (mem_erase.mpr ⟨un,r⟩) _ (mem_erase.mpr ⟨vn,s⟩)
  subst v
  exact ne (a.symm.trans ((same _ (mem_biUnion.mpr ⟨x,h,r⟩) un).symm.trans b))

end RowFrame
end ThreeEdges.Support.Policy
