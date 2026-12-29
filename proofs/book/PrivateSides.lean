import LastSpare
import BoardMoves

/-! # Private fixed components across all large rows of all witnesses -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition Relation
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {x y z w q : V} {C T W R D Q : Finset V} {K : Holds V}
    {J : SimpleGraph V} [DecidableRel J.Adj]

/-- A spare at a ready row with at least three occupants, attached to
a specific witness via a movable high and another high. -/
structure Offer (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : Sides V) (K : Holds V) (s : Sides V) (b : Bool) (q : V) (W : Finset V) where
  graph : SimpleGraph V
  dec : DecidableRel graph.Adj
  j : Witness G (s b) graph W
  row : Finset V
  label : Finset V
  pool : Finset V
  ready : P.Ready G r K s b row label pool
  size : 3 ≤ row.card
  spare : q ∈ pool
  high : V
  mate : V
  hrow : high ∈ row
  mrow : mate ∈ row
  ne : high ≠ mate
  first : HighAt graph W high
  second : HighAt graph W mate
  safe : ¬ Detachable graph W high ∨ W.card = 9

attribute [instance] Offer.dec

namespace Offer
variable (o : P.Offer G r K s b q W) (m : Reverse.Minimum G)
    (sel : P.Selected G r K) (sink : Sink (P.Move G r K b) s)
include o

theorem away : q ∉ s b :=
  Finset.disjoint_right.mp (o.ready.domain.cur.1.1.1 b).1.disj (o.ready.away o.spare)

include m sel

theorem visit : ∃ t, ReflTransGen (P.Move G r K b) s t ∧ q ∈ t b := by
  have a := o.ready.domain
  have h := mem_union_left o.pool o.hrow
  have k := mem_union_left o.pool o.mrow
  have move := a.exchange_high m sel h (mem_union_right _ o.spare) (o.ready.away o.spare)
    o.j o.first.1 o.first.2.ge
    ⟨o.mate,a.release _ k (o.ready.here o.mrow),a.adjacent sel h k o.ne⟩ o.safe
  exact ⟨_,.single move,by simp [exchange]⟩

/-- Both private neighbours are outside the original witness. -/
theorem two_outside : 2 ≤ degIn G (fixed G s b \ W) q := by
  classical
  have a := o.ready.domain
  have h := mem_union_left o.pool o.hrow
  have k := mem_union_left o.pool o.mrow
  have tr := a.trial m sel h (o.ready.here o.hrow) (mem_union_right _ o.spare) (o.ready.away o.spare)
  have d : P.Departure G r K s b o.high q o.graph W :=
    ⟨a.cur,o.j,o.first.1,o.first.2.ge,tr.movable,tr.hit,
      ⟨o.mate,a.release _ k (o.ready.here o.mrow),a.adjacent sel h k o.ne⟩,o.safe⟩
  let X := exchange s b o.high q b
  let A := W.erase o.high
  have sub : A ⊆ X := by
    intro v hv
    simp [X,exchange,(mem_erase.mp hv).1,o.j.sub (mem_erase.mp hv).2]
  have all := (tr.next.1.1.1 b).1
  have rq := (d.enters m tr.next).1
  have five : degIn G X q = 5 := (all.opposite (m.degree_le _) rq.1 rq.2).1
  have bound : degIn G A q ≤ 3 := by
    have sat := o.j.saturated (a.cur.1.1.1 b).1 (m.degree_le _) o.first.1 o.first.2.ge
    have many := o.size
    obtain ⟨u,uf,v,vf,uv,hu,hv,ud,vd,us,vs⟩ :=
      o.ready.qualifies m sel o.j o.first o.hrow (by omega)
    have iu : u ∈ anchors G (s b) o.high := mem_anchors.mpr ⟨(mem_filter.mp uf).1,hu⟩
    have iv : v ∈ anchors G (s b) o.high := mem_anchors.mpr ⟨(mem_filter.mp vf).1,hv⟩
    have uw := (mem_anchors.mp (sat.2.2.1.ge iu)).1
    have vw := (mem_anchors.mp (sat.2.2.1.ge iv)).1
    have noU : ¬ G.Adj q u := fun e => o.ready.excludes m sel o.spare ud e us o.j uw
    have noV : ¬ G.Adj q v := fun e => o.ready.excludes m sel o.spare vd e vs o.j vw
    have inc : insert u (insert v (anchors G A q)) ⊆ anchors G (s b) o.high := by
      refine insert_subset iu (insert_subset iv ?_)
      intro i h
      obtain ⟨ia,e⟩ := mem_anchors.mp h
      exact mem_anchors.mpr ⟨o.j.sub (mem_erase.mp ia).2,
        tr.sees m sel o.j (mem_erase.mp ia).2 (mem_erase.mp ia).1 e⟩
    have n := card_le_card inc
    rw [card_insert_of_notMem (by simp [uv,mem_anchors,noU]),
      card_insert_of_notMem (fun k => noV (mem_anchors.mp k).2)] at n
    have before := ((a.cur.1.1.1 b).1.opposite (m.degree_le _) tr.rel.1 tr.rel.2).1
    unfold degIn at before ⊢
    omega
  have cover : anchors G (X \ A) q ⊆ anchors G (fixed G s b \ W) q := by
    intro i h
    obtain ⟨ht,qi⟩ := mem_anchors.mp h
    obtain ⟨ix,no⟩ := mem_sdiff.mp ht
    simp only [X,exchange,↓reduceIte,mem_insert,mem_erase] at ix
    obtain ⟨ne,is⟩ := ix.resolve_left qi.ne.symm
    have out : i ∉ W := fun iw => no (mem_erase.mpr ⟨ne,iw⟩)
    have fixedI : i ∈ fixed G s b := mem_filter.mpr ⟨is,fun ri =>
      out (d.all_contacts m is ((d.meets m sel ri ne).mpr qi)).1⟩
    exact mem_anchors.mpr ⟨mem_sdiff.mpr ⟨fixedI,out⟩,qi⟩
  have sum := degIn_union (G := G) (disjoint_sdiff (s := A) (t := X)) q
  rw [union_sdiff_of_subset sub,five] at sum
  exact le_trans (show 2 ≤ degIn G (X \ A) q by omega) (card_le_card cover)

include sink
theorem absent (fc : C ⊆ fixed G s b) (conn : ConnOn G C)
    (zc : z ∈ C) (out : z ∉ W) (qz : G.Adj q z)
    {t : Sides V} (path : ReflTransGen (P.Move G r K b) s t)
    (off : q ∉ t b) {F : SimpleGraph V} (f : Witness G (t b) F T) : Disjoint C T := by
  classical
  have miss {i} (hi : HighAt o.graph W i) : ¬ G.Adj i z := by
    have sat := (o.j.saturated (o.ready.domain.cur.1.1.1 b).1 (m.degree_le _) hi.1 hi.2.ge).2.2.1
    exact fun e => out (mem_anchors.mp (sat.ge (mem_anchors.mpr ⟨(mem_filter.mp (fc zc)).1,e⟩))).1
  have big := o.size.trans (card_le_card (show o.row ⊆ (o.row ∪ o.pool) ∩ s b from
    subset_inter subset_union_left o.ready.here))
  exact o.ready.domain.parked_component m sel big
    (mem_inter.mpr ⟨mem_union_left _ o.hrow,o.ready.here o.hrow⟩)
    (mem_inter.mpr ⟨mem_union_left _ o.mrow,o.ready.here o.mrow⟩)
    o.ne sink (mem_union_right _ o.spare) (o.visit m sel) fc conn zc qz
    (miss o.first) (miss o.second) path off f

/-- The offers can be from different witnesses, or different rows. -/
theorem private_component {Y : Finset V} {u : V} (other : P.Offer G r K s b w Y)
    (fc : C ⊆ fixed G s b) (conn : ConnOn G C)
    (zc : z ∈ C) (out : z ∉ W) (qz : G.Adj q z)
    (uc : u ∈ C) (out' : u ∉ Y) (wu : G.Adj w u) : q = w := by
  by_contra ne
  apply cannot_park_both m sel sink _ _ (o.visit m sel) o.away other.away
  · refine ⟨Ne.symm ne,u,fc uc,wu,?_⟩
    intro t path off F T f
    exact Finset.disjoint_left.mp (o.absent m sel sink fc conn zc out qz path off f) uc
  · refine ⟨ne,z,fc zc,qz,?_⟩
    intro t path off F T f
    exact Finset.disjoint_left.mp (other.absent m sel sink fc conn uc out' wu path off f) zc

#print axioms two_outside
#print axioms private_component
end Offer
/-- The fixed exterior of even one such witness is disconnected.
The components remain distinct if we put back all old fixed vertices. -/
theorem Ready.separated_outside (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) s) (a : P.Ready G r K s b R D Q)
    (j : Witness G (s b) J W) (many : 3 ≤ R.card)
    (hx : x ∈ R) (hy : y ∈ R) (ne : x ≠ y)
    (first : HighAt J W x) (second : HighAt J W y)
    (safe : ¬ Detachable J W x ∨ W.card = 9) :
    ∃ z ∈ fixed G s b \ W, ∃ u ∈ fixed G s b \ W,
      ∀ C ⊆ fixed G s b, z ∈ C → u ∈ C → ¬ ConnOn G C := by
  have size := a.size
  obtain ⟨q,hq,w,hw,diff⟩ := one_lt_card.mp (show 1 < Q.card by omega)
  let atPool (i) (h : i ∈ Q) : P.Offer G r K s b i W :=
    ⟨J,_,j,R,D,Q,a,many,h,x,y,hx,hy,ne,first,second,safe⟩
  have contact (i) (h : i ∈ Q) : ∃ v ∈ fixed G s b \ W, G.Adj i v := by
    obtain ⟨v,hv⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) ((atPool i h).two_outside m sel))
    exact ⟨v,mem_anchors.mp hv⟩
  obtain ⟨z,zh,qz⟩ := contact q hq
  obtain ⟨u,uh,wu⟩ := contact w hw
  exact ⟨z,zh,u,uh,fun _ fc zc uc conn => diff
    ((atPool q hq).private_component m sel sink (atPool w hw) fc conn
      zc (mem_sdiff.mp zh).2 qz uc (mem_sdiff.mp uh).2 wu)⟩

#print axioms Ready.separated_outside
end ThreeEdges.Support.Policy
