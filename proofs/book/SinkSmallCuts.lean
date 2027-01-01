import SmallCutWalk
import Persistent

/-! # The incoming five neighbours in the original shuffle -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition Relation
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t u : Sides V} {b : Bool} {K : Holds V}
    {D A B Q R Z W F : Finset V} {v w x y z i : V} {c : V → ℕ}

open ThreeEdges.SmallCuts
variable {J : SimpleGraph V} [DecidableRel J.Adj]
    (d : P.Departure G r K s b x w J W) (m : Reverse.Minimum G)
    (next : (P.chosen G r).current K (exchange s b x w))

include d m next in
theorem Departure.cut_data :
    let S := (s b).erase x
    w ∉ S ∧ degIn G S x = 5 ∧ degIn G S w = 5 ∧ Together G S x 1 := by
  intro S
  have out : w ∉ S := fun h => d.outside (mem_of_mem_erase h)
  have rx := d.source m
  have rw' := (d.enters m next).1
  have l := ((d.cur.1.1.1 b).1.opposite (m.degree_le _) rx.1 rx.2).1
  have r := ((next.1.1.1 b).1.opposite (m.degree_le _) rw'.1 rw'.2).1
  have e := K6Free.degIn_insert_of_notMem (G := G) (x := x) (notMem_erase x (s b))
  rw [insert_erase rx.1] at e
  rw [show exchange s b x w b = insert w S by simp [exchange,S],
    K6Free.degIn_insert_of_notMem out] at r
  refine ⟨out,by simpa [S,l] using e.symm,by simpa using r,?_⟩
  have cap := (d.witness.saturated (d.cur.1.1.1 b).1 (m.degree_le _) d.mem d.high).2.1
  apply SmallCuts.critical d.witness.critical d.witness.edges d.mem cap.le
    (erase_subset_erase x d.witness.sub)
  intro v t
  obtain ⟨h,a⟩ := mem_anchors.mp t
  exact mem_erase.mpr ⟨a.ne.symm,(d.all_contacts m (mem_of_mem_erase h) a).1⟩

include m in
theorem cut_walk (path : ReflTransGen (P.Move G r K b) s t) :
    ReflTransGen (SmallCuts.Step G 1) (s b) (t b) := by
  induction path with
  | refl => exact .refl
  | @tail u v _ e ih =>
    obtain ⟨L,dec,T,y,z,g,rfl,n⟩ := e
    obtain ⟨out,l,r,p⟩ := g.cut_data m n
    exact ih.tail ⟨(u b).erase y,y,z,(insert_erase (g.source m).1).symm,
      by simp [exchange],notMem_erase y (u b),out,by omega,by omega,p⟩

include d m next in
/-- Every cut of the continuing vertices with at most one edge
keeps the entire incoming neighbourhood on one side. -/
theorem Departure.together (sink : Sink (P.Move G r K b) s) :
    Together G ((s b).erase x) w 1 := by
  have move : P.Move G r K b s (exchange s b x w) := ⟨J,_,W,x,w,d,rfl,next⟩
  have path := cut_walk m (sink _ (.single move))
  obtain ⟨out,l,r,p⟩ := d.cut_data m next
  apply SmallCuts.recurrent (notMem_erase x (s b)) out (by omega) (by omega) p
  rw [insert_erase (d.source m).1]
  simpa only [exchange,↓reduceIte] using path

#print axioms SmallCuts.recurrent
#print axioms Departure.together
end ThreeEdges.Support.Policy
