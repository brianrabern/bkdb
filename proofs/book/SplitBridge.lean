import IsolatedHigh

/-! # Undoing a split at a tip with only one high neighbour -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {x y w z : V} {R Q D E : Finset V}
open BK9.V3
variable {J : SimpleGraph V} [DecidableRel J.Adj] {W X Y C T : Finset V}
    {K : Holds V} {u v : V}

variable {A B L U : Finset V} {a c : V} {F : SimpleGraph V} [DecidableRel F.Adj]

open LowTriangle

omit [Fintype V] in
theorem two_slots (eq : degIn J R x = 2) (ar : a ∈ R) (xa : J.Adj x a) :
    ∃ p ∈ R, J.Adj x p ∧ p ≠ a ∧ anchors J R x = {a,p} := by
  change (anchors J R x).card = 2 at eq
  obtain ⟨p,hp,off⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a} : Finset V).card < (anchors J R x).card by simp [eq])
  have pa := mt mem_singleton.mpr off
  refine ⟨p,(mem_anchors.mp hp).1,(mem_anchors.mp hp).2,pa,Eq.symm ?_⟩
  exact eq_of_subset_of_card_le (insert_subset (mem_anchors.mpr ⟨ar,xa⟩)
    (singleton_subset_iff.mpr hp)) (by simp [eq,Ne.symm pa])

structure Restrictions (J : SimpleGraph V) [DecidableRel J.Adj] (W T : Finset V)
    (x y a : V) : Prop where
  single : ∀ z, HighAt J W z → J.Adj x z → z = a
  apart : ∀ U c, LowTriangle J W U a c → ∀ p ∈ rest W T x y, p ≠ a →
    J.Adj x p → J.Adj a p → False
  bridge : ∀ p ∈ rest W T x y, p ≠ a → J.Adj x p →
    ∀ z ∈ rest W T x y, J.Adj y z → J.Adj z a → J.Adj z p → False

omit [Fintype V] in
theorem split_bridge (h : CriticalOn J W) (cap : ∀ v ∈ W, degIn J W v ≤ 5)
    (peel : Peel J W T x y) (cl : HighClusters J W) (d : LowTriangle J W T x y)
    (ha : HighAt J W a) (xa : J.Adj x a) (res : Restrictions J W T x y a) : False := by
  classical
  let H := reduced J W T x y
  let R := LowTriangle.rest W T x y
  let S := insert x R
  have k := d.reverse_join h
  have ar : a ∈ R := ((d.high_cases ha).resolve_left xa.ne.symm).resolve_left
    (fun e => d.missing (e ▸ xa))
  have ch := d.critical h
  have cap' := d.cap h cap
  have l := (peel.reduce d h).peel_splits ch cap' (d.cluster_reduce h cap cl)
  have old : H.Adj x a := (k.split _ ar).mpr (.inl xa)
  have iso : IsolatedHigh H S a := by
    refine ⟨(d.reduced_high h cap).mpr ⟨ar,ha⟩,?_⟩
    intro z hz az
    obtain ⟨zr,zh⟩ := (d.reduced_high h cap).mp hz
    exact az.ne.symm (res.single z zh (cl x z a (d.tip_high h cap).1 zh ha
      (fun e => k.x_out (e.symm ▸ zr)) xa ((k.interior _ zr _ ar).mp az.symm)))
  obtain ⟨U,c,t,pair⟩ := isolated_shape l iso
  have deg := d.degrees h (cap _ d.hx) (cap _ d.hy)
  obtain ⟨p,pr,xp,pa,eq⟩ := two_slots deg.2.2.1 ar xa
  have low (z) (zs : z ∈ S) (nh : ¬ HighAt H S z) : z ∈ lowPart H 4 S := by
    have lo := ch.min_degree zs
    have hi := cap' z zs
    have ne : degIn H S z ≠ 5 := fun e => nh ⟨zs,e⟩
    exact mem_filter.mpr ⟨zs,by change 4 ≤ degIn H S z at lo; change degIn H S z ≤ 5 at hi; omega⟩
  have pl := low p (mem_insert_of_mem pr) (fun hp =>
    pa (res.single _ ((d.reduced_high h cap).mp hp).2 xp))
  have xl : x ∈ lowPart H 4 S := mem_filter.mpr ⟨mem_insert_self ..,deg.2.2.2.2.1⟩
  -- Any common neighbour other than p must go to y. It sees p through the low x.
  have common (z) (zs : z ∈ S) (xz : H.Adj x z) (az : H.Adj a z) (zp : z ≠ p) : False := by
    have zr := (mem_insert.mp zs).resolve_left xz.ne.symm
    have yz := ((k.split _ zr).mp xz).resolve_left (by
      intro e
      have hz : z ∈ anchors J R x := mem_anchors.mpr ⟨zr,e⟩
      rw [eq] at hz
      exact zp (mem_singleton.mp ((mem_insert.mp hz).resolve_left az.ne.symm)))
    have zl := low z zs (fun hz => iso.2 _ hz az)
    exact res.bridge p pr pa xp z zr yz ((k.interior _ zr _ ar).mp az.symm)
      ((k.interior _ zr _ pr).mp (l.low_cliques _ zl _ xl _ pl zp xz.symm
        ((k.split _ pr).mpr (.inl xp))))
  by_cases xu : x ∈ U
  · obtain ⟨z,zu,no⟩ := exists_mem_notMem_of_card_lt_card
      (show ({x,p} : Finset V).card < U.card by rw [t.size]; exact lt_of_le_of_lt (card_le_two) (by decide))
    simp only [mem_insert,mem_singleton,not_or] at no
    exact common z (mem_filter.mp (t.low zu)).1 (t.clique _ xu _ zu (Ne.symm no.1))
      (t.first _ zu) no.2
  have xr : x ∈ LowTriangle.rest S U a c := by
    have xc : x ≠ c := fun e => t.missing (e ▸ old.symm)
    exact mem_sdiff.mpr ⟨mem_insert_self ..,by simp [old.ne,xc,xu]⟩
  obtain ⟨z,zr,az,zx,_⟩ := two_slots
    (t.degrees ch (cap' _ t.hx) (cap' _ t.hy)).2.2.1 xr old.symm
  by_cases zp : z = p
  · subst z
    exact res.apart U c (lift_triangle d h cap t xu) p pr pa xp ((k.interior _ ar _ pr).mp az)
  exact common z (mem_sdiff.mp zr).1 (pair _ (mem_anchors.mpr ⟨xr,old.symm⟩)
    _ (mem_anchors.mpr ⟨zr,az⟩) zx.symm) az zp

#print axioms split_bridge
end ThreeEdges.Support.Policy
