import PairedMoves

/-! # A tree meeting the departing high contains every remaining mate -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {x y w z : V} {R Q D E : Finset V}
open BK9.V3
variable {J : SimpleGraph V} [DecidableRel J.Adj] {W X Y C T : Finset V}
    {K : Holds V} {u v : V}


structure Departure (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : Sides V) (K : Holds V) (s : Sides V) (b : Bool) (x w : V)
    (J : SimpleGraph V) [DecidableRel J.Adj] (W : Finset V) : Prop where
  cur : (P.chosen G r).current K s
  witness : Witness G (s b) J W
  mem : x ∈ W
  high : 5 ≤ degIn J W x
  movable : P.Movable G s b x
  hit : w ∈ anchors G (s (!b)) x
  mate : ∃ y, Release G (s b) y ∧ G.Adj x y
  safe : (¬ Detachable J W x) ∨ W.card = 9

namespace Departure
variable (d : P.Departure G r K s b x w J W) (m : Reverse.Minimum G) (sel : P.Selected G r K)
include d m

theorem source : Release G (s b) x :=
  ⟨d.witness.sub d.mem,(d.witness.saturated (d.cur.1.1.1 b).1 (m.degree_le _) d.mem d.high).1⟩

theorem all_contacts (vs : v ∈ s b) (xv : G.Adj x v) : v ∈ W ∧ J.Adj x v := by
  have e := (d.witness.saturated (d.cur.1.1.1 b).1 (m.degree_le _) d.mem d.high).2.2.1
  exact mem_anchors.mp (e.ge (mem_anchors.mpr ⟨vs,xv⟩))

include sel
theorem meets (rv : Release G (s b) v) (ne : v ≠ x) :
    G.Adj x v ↔ G.Adj w v := by
  have rx := d.source m
  constructor
  · intro e
    have h := sel.separated.common s d.cur b x v rx rv e
    exact (mem_anchors.mp (h.le d.hit)).2.symm
  intro e
  have a := d.cur.1.1
  have f := rx.face m a.1
  have eq := (a.1 b).1.opp_coincide m.degree_le rv.1 rv.2 f.sub f.four d.hit e.symm
  apply release_sees m sel a rx v _ ne
  rw [eq]
  exact mem_carrier.mpr (.inr fun _ h => (mem_anchors.mp h).2)

/-- If a tree touching x cuts off only part of the witness, it gives
a detachable four at x. At nine the three vertices left on the
other shore see both tips, so no release mate can lie there. -/
theorem covers (rv : Release G (s b) v) (ne : v ≠ x)
    (c : C ∈ counted G (((s b).erase x).erase v)) (uc : u ∈ C) (xu : G.Adj x u) :
    v ∈ W ∧ ((W.erase x).erase v ⊆ C ∨
      (¬ G.Adj x v ∧ ∀ y, Release G (s b) y → G.Adj x y → y ∈ C)) := by
  have j := d.witness
  have p := (d.cur.1.1.1 b).1
  obtain ⟨cs,tree,closed⟩ := mem_counted.mp c
  have ⟨nv,nx,us⟩ : u ≠ v ∧ u ≠ x ∧ u ∈ s b := by simpa using cs uc
  have uw := (d.all_contacts m us xu).1
  have vw : v ∈ W := by
    by_contra no
    have sub : W.erase x ⊆ ((s b).erase x).erase v := fun _ h =>
      mem_erase.mpr ⟨fun e => no (e ▸ mem_of_mem_erase h),erase_subset_erase _ j.sub h⟩
    have all := conn_in_closed (j.critical.two_connected.2 x d.mem) j.edges sub closed
      (not_disjoint_iff.mpr ⟨u,uc,mem_erase.mpr ⟨nx,uw⟩⟩)
    have num := (tree.sparse all ⟨_,mem_erase.mpr ⟨nx,uw⟩⟩).2
      (by rw [card_erase_of_mem d.mem]; have := j.large p.left; omega)
    have lo := sum_le_sum (s := W.erase x) (fun z hz => j.lower (mem_of_mem_erase hz))
    rw [sum_const,smul_eq_mul,card_erase_of_mem d.mem] at lo
    have eq := incidence_insert (G := G) (notMem_erase x W)
    rw [insert_erase d.mem] at eq
    have bound := (degIn_mono (G := G) ((erase_subset x W).trans j.sub) x).trans
      (p.opposite (m.degree_le _) (d.source m).1 (d.source m).2).1.le
    rw [card_erase_of_mem d.mem] at num
    have := j.large p.left
    have high : 5 ≤ degIn G W x := d.high.trans (card_le_card (j.anchors_le x))
    unfold incidences at *
    rw [← sum_erase_add _ _ d.mem] at eq
    omega
  refine ⟨vw,?_⟩
  let A := (W.erase x).erase v
  let T := A ∩ C
  have sub := erase_subset_erase v (erase_subset_erase x j.sub)
  have ah : A ⊆ W := (erase_subset ..).trans (erase_subset ..)
  have ut : u ∈ T := mem_inter.mpr ⟨mem_erase.mpr ⟨nv,mem_erase.mpr ⟨nx,uw⟩⟩,uc⟩
  apply or_iff_not_imp_left.mpr
  intro bad
  obtain ⟨y,ya,yc⟩ := not_subset.mp bad
  have xa : x ∉ A := by simp [A]
  have va : v ∉ A := notMem_erase _ _
  have eq : A \ C ∪ T = A := sdiff_union_inter ..
  have pair : PairShores J W (A \ C) T x v := by
    refine ⟨?_,eq.symm ▸ xa,eq.symm ▸ va,ne.symm,?_,⟨y,mem_sdiff.mpr ⟨ya,yc⟩⟩,⟨u,ut⟩,?_⟩
    · rw [eq]
      unfold A
      rw [insert_erase (mem_erase.mpr ⟨ne,vw⟩),insert_erase d.mem]
    · exact Finset.disjoint_left.mpr fun _ h k => (mem_sdiff.mp h).2 (mem_inter.mp k).2
    intro l hl t ht e
    exact (mem_sdiff.mp hl).2 (closed t (mem_inter.mp ht).2 l (sub (mem_sdiff.mp hl).1)
      (j.edges e).symm)
  have miss := (pair.order j.critical).elim (fun o => o.missing j.critical)
    (fun o => o.missing j.critical)
  have empty : Disjoint (anchors J T x) (anchors J T v) := by
    apply Finset.disjoint_left.mpr
    intro t h k
    obtain ⟨ht,xt⟩ := mem_anchors.mp h
    have tv := (j.edges (mem_anchors.mp k).2).symm
    have rt := shared_release m p j d.mem vw ne.symm c (mem_inter.mp ht).2
      (ah (mem_inter.mp ht).1) (j.edges xt).symm tv
    have common := sel.separated.common s d.cur b t v rt rv tv
    have xt' := sel.separated.common s d.cur b x t (d.source m) rt (j.edges xt)
    exact miss (d.all_contacts m rv.1 ((d.meets m sel rv ne).mpr
      (mem_anchors.mp ((xt'.trans common).le d.hit)).2.symm)).2
  obtain ⟨o,four,_⟩ := tree_shore j pair ((card_le_card (j.anchors_le x)).trans
    (j.upper p (m.degree_le _) d.mem)) ((card_le_card (j.anchors_le v)).trans
    (j.upper p (m.degree_le _) vw)) tree inter_subset_right (by rw [disjoint_iff_inter_eq_empty.mp empty]; simp)
  have nine := d.safe.resolve_left (fun h => h ⟨v,_,_,o,four⟩)
  have far : ¬ G.Adj x v := fun e => miss (d.all_contacts m rv.1 e).2
  refine ⟨far,?_⟩
  intro z rz xz
  have zv : z ≠ v := fun e => far (e ▸ xz)
  have za : z ∈ A := mem_erase.mpr ⟨zv,mem_erase.mpr
    ⟨xz.ne.symm,(d.all_contacts m rz.1 xz).1⟩⟩
  by_contra out
  have left : (A \ C).card = 3 := by
    have count := card_union_of_disjoint (show Disjoint (A \ C) T from
      Finset.disjoint_left.mpr fun _ h k => (mem_sdiff.mp h).2 (mem_inter.mp k).2)
    rw [eq] at count
    have a : A.card = 7 := by
      rw [show A = (W.erase x).erase v from rfl,card_erase_of_mem (mem_erase.mpr ⟨ne,vw⟩),
        card_erase_of_mem d.mem,nine]
    omega
  have deg := (boundary_count j.critical o ((card_le_card (j.anchors_le x)).trans
    (j.upper p (m.degree_le _) d.mem)) ((card_le_card (j.anchors_le v)).trans
    (j.upper p (m.degree_le _) vw))).2.1
  have all : anchors J (A \ C) v = A \ C :=
    eq_of_subset_of_card_le (filter_subset _ _) (left.trans deg.symm).le
  have vz := j.edges (mem_anchors.mp (all.ge (mem_sdiff.mpr ⟨za,out⟩))).2
  have same := (sel.separated.common s d.cur b x z (d.source m) rz xz).trans
    (sel.separated.common s d.cur b z v rz rv vz.symm)
  exact far ((d.meets m sel rv ne).mpr (mem_anchors.mp (same.le d.hit)).2.symm)

/-- A tree avoiding w would contain the mate. This leaves just the
case where the mate was deleted. Then the density argument applies. -/
theorem seen (rv : Release G (s b) v) (ne : v ≠ x)
    (c : C ∈ counted G (((s b).erase x).erase v)) (uc : u ∈ C) (xu : G.Adj x u) :
    ∃ t ∈ C, G.Adj w t := by
  by_contra! no
  obtain ⟨vw,inc⟩ := d.covers m sel rv ne c uc xu
  obtain ⟨y,ry,xy⟩ := d.mate
  rcases inc with inc | ⟨_,all⟩
  case inr => exact no _ (all y ry xy) ((d.meets m sel ry xy.ne.symm).mp xy)
  have yv : y = v := by
    by_contra diff
    exact no _ (inc (mem_erase.mpr ⟨diff,mem_erase.mpr
      ⟨xy.ne.symm,(d.all_contacts m ry.1 xy).1⟩⟩)) ((d.meets m sel ry xy.ne.symm).mp xy)
  subst y
  have j := d.witness
  have p := (d.cur.1.1.1 b).1
  have xv := (d.all_contacts m rv.1 xy).2
  let T := (W.erase x).erase v
  have sub : T ⊆ W := (erase_subset ..).trans (erase_subset ..)
  have avoid (t) (ht : t ∈ T) (rt : Release G (s b) t) :
      ¬ G.Adj x t ∧ ¬ G.Adj v t := by
    have wt := no _ (inc ht)
    have vx := sel.separated.common s d.cur b x v (d.source m) rv xy
    exact ⟨fun e => wt ((d.meets m sel rt e.ne.symm).mp e),fun e =>
      wt (mem_anchors.mp ((vx.trans (sel.separated.common s d.cur b v t rv rt e)).le d.hit)).2.symm⟩
  apply no_cover j (mem_counted.mp c).2.1 inc
    (by rw [insert_erase (mem_erase.mpr ⟨ne,vw⟩),insert_erase d.mem])
    (by simp) (notMem_erase _ _) xv
    ((card_le_card (j.anchors_le x)).trans (j.upper p (m.degree_le _) d.mem))
    ((card_le_card (j.anchors_le v)).trans (j.upper p (m.degree_le _) vw))
  · apply Finset.disjoint_left.mpr
    intro t a b
    obtain ⟨ht,xt⟩ := mem_anchors.mp a
    have rt := shared_release m p j d.mem vw ne.symm c (inc ht) (sub ht)
      (j.edges xt).symm (j.edges (mem_anchors.mp b).2).symm
    exact (avoid t ht rt).1 (j.edges xt)
  intro t ht hi
  have tw := sub ht
  have rt : Release G (s b) t := ⟨j.sub tw,(j.saturated p (m.degree_le _) tw hi).1⟩
  exact ⟨fun e => (avoid t ht rt).1 (j.edges e).symm,fun e => (avoid t ht rt).2 (j.edges e).symm⟩

#print axioms seen
end Departure
end ThreeEdges.Support.Policy
