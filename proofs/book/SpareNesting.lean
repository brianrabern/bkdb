import RowCharge

/-! # Compare the old parts of two returns, regardless of their exteriors -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition Relation TwoExits
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t p : Sides V} {b : Bool}
    {x w q : V} {J F I : SimpleGraph V} [DecidableRel J.Adj]
    [DecidableRel F.Adj] [DecidableRel I.Adj]
    {W T B Y S A C : Finset V} {K : Holds V}

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) s)
    (d : P.Departure G r K s b x w J W)
    (next : (P.chosen G r).current K (exchange s b x w))
    (path : ReflTransGen (P.MoveAvoiding G r K b (W.erase x)) (exchange s b x w) t)
    (cur : (P.chosen G r).current K t) (f : Witness G (t b) F T)
    (other : P.Departure G r K s b x q J W)
    (after : (P.chosen G r).current K (exchange s b x q))
    (walk : ReflTransGen (P.MoveAvoiding G r K b (W.erase x)) (exchange s b x q) p)
    (now : (P.chosen G r).current K p) (j : Witness G (p b) I Y)
    (hit : (W.erase x ∩ T).Nonempty) (touch : (W.erase x ∩ Y).Nonempty)
    (few : exits G t b T T ≤ 3) (small : exits G p b Y Y ≤ 3)

variable {R D Q : Finset V}
    (rd : P.Ready G r K s b R D Q) (hx : x ∈ R) (size : 3 ≤ R.card)
    (hw : w ∈ Q) (hq : q ∈ Q)
include m sel sink d next path cur f other after walk now j rd hx size hw hq

/-- Two old neighbours of x disappear under every replacement.
Together the retained neighbours and the stationary row fit in three places. -/
theorem Ready.common_three :
    (R.erase x ∪ anchors J ((W.erase x ∩ T) ∪ (W.erase x ∩ Y)) x).card ≤ 3 := by
  classical
  have high : HighAt J W x := ⟨d.mem,le_antisymm (capJ m d.cur d.witness _ d.mem) d.high⟩
  obtain ⟨u,uf,v,vf,uv,hu,hv,ud,vd,us,vs⟩ :=
    rd.qualifies m sel d.witness high hx (by omega)
  have uw := (d.all_contacts m (mem_filter.mp uf).1 hu).1
  have vw := (d.all_contacts m (mem_filter.mp vf).1 hv).1
  have tr := d.reverse_at m sel sink next path cur
  have alt := other.reverse_at m sel sink after walk now
  let L := R.erase x ∪ anchors J ((W.erase x ∩ T) ∪ (W.erase x ∩ Y)) x
  have miss {z} (zf : z ∈ fixed G s b) (xz : G.Adj x z) (zw : z ∈ W)
      (zd : z ∉ D) (zs : degIn G (R ∪ Q) z ≤ R.card) : z ∉ L := by
    intro h
    rcases mem_union.mp h with zr|k
    · exact zd (rd.domain.support sel m (mem_union_left Q (mem_of_mem_erase zr))).1
    rcases mem_union.mp (mem_anchors.mp k).1 with zt|zy
    · have ne : z ≠ w := fun eq => d.outside (eq ▸ (mem_filter.mp zf).1)
      exact rd.excludes m sel hw zd (tr.sees m sel f (mem_inter.mp zt).2 ne xz) zs d.witness zw
    have ne : z ≠ q := fun eq => other.outside (eq ▸ (mem_filter.mp zf).1)
    exact rd.excludes m sel hq zd (alt.sees m sel j (mem_inter.mp zy).2 ne xz) zs d.witness zw
  have inc : insert u (insert v L) ⊆ anchors G (s b) x := by
    refine insert_subset (mem_anchors.mpr ⟨(mem_filter.mp uf).1,hu⟩)
      (insert_subset (mem_anchors.mpr ⟨(mem_filter.mp vf).1,hv⟩) ?_)
    intro i h
    rcases mem_union.mp h with k|k
    · obtain ⟨ne,ir⟩ := mem_erase.mp k
      exact mem_anchors.mpr ⟨rd.here ir,rd.domain.adjacent sel
        (mem_union_left Q hx) (mem_union_left Q ir) ne.symm⟩
    obtain ⟨iz,e⟩ := mem_anchors.mp k
    have ia : i ∈ W.erase x := (union_subset inter_subset_left inter_subset_left) iz
    exact mem_anchors.mpr ⟨d.witness.sub (mem_of_mem_erase ia),d.witness.edges e⟩
  have n := card_le_card inc
  have mu := miss uf hu uw ud us
  rw [card_insert_of_notMem (by simp [uv,mu]),card_insert_of_notMem (miss vf hv vw vd vs)] at n
  have five := ((d.cur.1.1.1 b).1.opposite (m.degree_le _) (d.source m).1 (d.source m).2).1
  change L.card ≤ 3
  unfold degIn at five
  omega

include hit touch few small in
/-- Compare any two quiet walks. The old parts of their small returns
form a chain, even when the walks have different lengths. -/
theorem Ready.nested :
    W.erase x ∩ T ⊆ W.erase x ∩ Y ∨ W.erase x ∩ Y ⊆ W.erase x ∩ T := by
  have row (a) (ha : a ∈ Q) : R.erase x ⊆ anchors G (W.erase x) a := by
    intro i k
    obtain ⟨ne,ir⟩ := mem_erase.mp k
    have mem := mem_union_left Q ir
    have xi := rd.domain.adjacent sel (mem_union_left Q hx) mem ne.symm
    have ai := rd.domain.adjacent sel (mem_union_right R ha) mem
      (fun eq => Finset.disjoint_left.mp (d.cur.1.1.1 b).1.disj (rd.here ir) (eq ▸ rd.away ha))
    exact mem_anchors.mpr ⟨mem_erase.mpr ⟨ne,(d.all_contacts m (rd.here ir) xi).1⟩,ai⟩
  have crit : CriticalOn J (insert x (W.erase x)) := by rw [insert_erase d.mem]; exact d.witness.critical
  exact nested_returns crit (notMem_erase _ _) inter_subset_left inter_subset_left
    (show 2 ≤ (R.erase x).card by rw [card_erase_of_mem hx]; omega)
    (rd.common_three m sel sink d next path cur f other after walk now j hx size hw hq)
    (d.row_charge m sel sink next path cur f (row _ hw) hit few)
    (other.row_charge m sel sink after walk now j (row _ hq) touch small)

#print axioms Ready.nested
end ThreeEdges.Support.Policy
