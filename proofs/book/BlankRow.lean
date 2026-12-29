import RowAlternatives
import BlankPacking

/-! # The lists at every blank depend only on the fixed vertices -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition Palette
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {K : Holds V} {Y R I Z F : Finset V} {x w : V} {c : V → ℕ}

/-- For a blank x, the stationary members R are the other releases
in its group. I consists of x and any individually blocked alternatives
from the opposite four. -/
structure FixedRow (G : SimpleGraph V) [DecidableRel G.Adj] (R I Z F : Finset V)
    extends Palette.Alternatives G R I Z where
  sub : F ⊆ Z
  contacts : ∀ v ∈ R ∪ I, anchors G Z v = anchors G F v

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (p : P.BestPaint G r K s b Y) (pack : Packed G (s b) (s b \ Y))
    (blank : x ∈ s b \ Y)
include m sel p pack blank

/-- This needs no high, witness on a specified support, or ready row. -/
theorem Packed.row (old : R = (releaseGroup G (s b) x).erase x)
    (xi : x ∈ I) (choices : I ⊆ insert x (anchors G (s (!b)) x))
    (blocked : ∀ i ∈ I, ¬ ColOn G (insert i Y) 4) :
    R ∪ (Y \ R) = Y ∧ FixedRow G R I (Y \ R) (fixed G s b) := by
  classical
  let D := releaseGroup G (s b) x
  let Q := anchors G (s (!b)) x
  let Z := Y \ R
  have rx := p.release blank m sel
  have q := rx.face m p.cur.1.1.1
  have xd : x ∈ D := mem_filter.mpr ⟨rx.1,rx,.inl rfl⟩
  have row : Row G (s b) D x := fun _ h => (mem_filter.mp h).2
  have ds : D ⊆ s b := fun v h => (row v h).1.1
  have cross (u) (h : u ∈ D) (v) (k : v ∈ Q) : G.Adj u v :=
    (mem_anchors.mp ((row.common sel p.cur xd h).le k)).2
  have cl : CliqueOn G (D ∪ Q) := by
    intro u h v k ne
    rcases mem_union.mp h with a|a <;> rcases mem_union.mp k with g|g
    · exact ((row.pivot sel m p.cur xd a v g).2).resolve_left ne.symm
    · exact cross u a v g
    · exact (cross v g u a).symm
    exact q.four.isClique a g ne
  have rd : R ⊆ D := old.le.trans (erase_subset ..)
  have ry : R ⊆ Y := by
    intro v h
    by_contra no
    exact pack.independent sdiff_subset blank (mem_sdiff.mpr ⟨ds (rd h),no⟩)
      ((row v (rd h)).2.resolve_left (mem_erase.mp (old.le h)).1)
  have cov : R ∪ Z = Y := union_sdiff_of_subset ry
  have sub : R ∪ I ⊆ D ∪ Q :=
    union_subset (rd.trans subset_union_left)
      (choices.trans (insert_subset (mem_union_left _ xd) subset_union_right))
  have ink : fixed G s b ⊆ Z := by
    intro u h
    obtain ⟨us,no⟩ := mem_filter.mp h
    exact mem_sdiff.mpr ⟨by_contra fun miss => no (p.release (mem_sdiff.mpr ⟨us,miss⟩) m sel),
      fun k => no (row _ (rd k)).1⟩
  have apart : Disjoint (D ∪ Q) Z := by
    apply Finset.disjoint_left.mpr
    intro v h k
    obtain ⟨vy,vr⟩ := mem_sdiff.mp k
    rcases mem_union.mp h with vd | vq
    · exact vr (old.ge (mem_erase.mpr ⟨fun e => (mem_sdiff.mp blank).2 (e ▸ vy),vd⟩))
    exact Finset.disjoint_left.mp (p.cur.1.1.1 b).1.disj (p.sub vy) (q.sub vq)
  refine ⟨cov,⟨⟨fun _ h _ k => cl _ (sub h) _ (sub k),⟨x,xi⟩,?_,?_⟩,ink,?_⟩⟩
  · intro v h
    have cap := (degIn_le_degree (G := G) ((D ∪ Q) ∪ Z) v).trans (m.degree_le _)
    rw [degIn_union apart] at cap
    have inc : (D ∪ Q).erase v ⊆ anchors G (D ∪ Q) v := fun u a =>
      mem_anchors.mpr ⟨(mem_erase.mp a).2,cl _ (sub h) _ (mem_erase.mp a).2 (mem_erase.mp a).1.symm⟩
    have le : ((D ∪ Q).erase v).card ≤ degIn G (D ∪ Q) v := card_le_card inc
    rw [card_erase_of_mem (sub h),card_union_of_disjoint
      ((p.cur.1.1.1 b).1.disj.mono ds q.sub),q.four.card_eq] at le
    have size : R.card = D.card - 1 := old ▸ card_erase_of_mem xd
    have := card_pos.mpr (show D.Nonempty from ⟨x,xd⟩)
    change R.card + degIn G Z v ≤ 5
    omega
  · intro i h
    rw [show R ∪ (Y \ R) = Y from cov]
    exact blocked i h
  intro v h
  refine Subset.antisymm ?_ (filter_subset_filter _ ink)
  intro u a
  obtain ⟨uz,e⟩ := mem_anchors.mp a
  have us := p.sub (mem_sdiff.mp uz).1
  refine mem_anchors.mpr ⟨mem_filter.mpr ⟨us,?_⟩,e⟩
  intro ru
  have ud : u ∈ D := by
    refine mem_filter.mpr ⟨us,ru,or_iff_not_imp_left.mpr fun ne => ?_⟩
    rcases mem_union.mp (sub h) with vd|vq
    · have eq := (row.common sel p.cur xd vd).trans
        (sel.separated.common s p.cur b v u (row v vd).1 ru e)
      apply release_sees m sel p.cur.1.1 rx u _ ne
      rw [eq]
      exact mem_carrier.mpr (.inr fun _ k => (mem_anchors.mp k).2)
    have eq := (p.cur.1.1.1 b).1.opp_coincide m.degree_le us ru.2 q.sub q.four vq e.symm
    apply release_sees m sel p.cur.1.1 rx u _ ne
    rw [eq]
    exact mem_carrier.mpr (.inr fun _ k => (mem_anchors.mp k).2)
  exact Finset.disjoint_left.mp apart (mem_union_left _ ud) uz

#print axioms Packed.row
end ThreeEdges.Support.Policy
