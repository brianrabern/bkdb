import MovingFamily

/-! # Recovering the witness contacts from the ambient graph at every state -/

namespace BK9.V3.Slots.MovingFamily
open Finset SimpleGraph HighLabels BK9.V3.Partition
variable {A N V : Type*} [DecidableEq V] [Fintype V]
    {F : Restriction A N V} {G J : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel J.Adj]
    {s : A} {S T : Finset V} {P : Finset (Finset V)} {x y : V} {n : N}
    (M : MovingFamily G F) (occ : M.occurs s J S P)
include occ

theorem high_contacts (hx : HighAt J S x) : anchors J S x = anchors G (F.H s) x := by
  obtain ⟨B,h⟩ := M.primary s
  exact ((M.inputs occ).witness.saturated h (M.bound x) hx.1 hx.2.ge).2.2.1

theorem positions : CandidatePositions F s J S P := by
  have i := M.inputs occ
  refine ⟨i.witness.sub,i.fixed,i.moving,?_,?_,i.lone⟩
  · intro a b n k ha bs e an bk
    obtain ⟨_,hi⟩ := i.moving ha
    exact M.nodes.same ⟨hi.1,an⟩ (mem_inter.mpr ⟨bk,i.witness.sub bs⟩) (i.witness.edges e)
  · intro a b n ha an bc bh ne
    obtain ⟨_,hi⟩ := i.moving ha
    have e := M.nodes.touch ⟨hi.1,an⟩ bc bh ne
    have mem : b ∈ anchors G (F.H s) a := mem_anchors.mpr ⟨bh,e⟩
    rw [← M.high_contacts occ ha.1] at mem
    exact mem_anchors.mp mem

theorem tips (d : LowTriangle J S T x y) : HighAt J S x ∧ HighAt J S y := by
  classical
  obtain ⟨B,h⟩ := M.primary s
  have w := (M.inputs occ).witness
  exact d.tip_high w.critical (w.critical_cap h M.bound)

theorem no_candidate_rows (d : LowTriangle J S T x y) (xn : x ∈ F.family.pool n) :
    Disjoint T (F.family.pool n) := by
  have i := M.inputs occ
  have q := M.positions occ
  obtain ⟨hx,hy⟩ := M.tips occ d
  apply Finset.disjoint_left.mpr
  intro u ut un
  by_cases mark : ∃ Q ∈ P, y ∈ Q
  · obtain ⟨Q,hQ,yQ⟩ := mark
    obtain ⟨sub,size,cl⟩ := i.labels.fours _ hQ
    have e := d.swap.complete_tip sub size cl yQ hy.2.le
    exact i.fixed hQ (mem_of_mem_erase (e.symm ▸ ut : u ∈ Q.erase y)) un
  have oy : OffHigh J S P y := ⟨hy,fun Q hQ yQ => mark ⟨Q,hQ,yQ⟩⟩
  obtain ⟨k,_,yk⟩ := q.moving oy
  have eq := q.same oy (mem_filter.mp (d.low ut)).1 (d.second _ ut) yk un
  subst k
  exact d.missing (q.touch oy yk (Displays.WitnessPlacement.in_carrier xn)
    (q.inside d.hx) d.ne.symm).2.symm

end BK9.V3.Slots.MovingFamily
