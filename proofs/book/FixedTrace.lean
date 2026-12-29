import Pendant
import DomainWalk

/-! # Fixed neighbours stay compulsory through arbitrary intervening moves -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition Relation
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t : Sides V} {b : Bool}
    {v z x y w : V} {C T W A : Finset V} {K : Holds V}
    {J F : SimpleGraph V} [DecidableRel J.Adj] [DecidableRel F.Adj]

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
include m sel

/-- A component made entirely of fixed vertices after removing a fixed v
was already a component. Otherwise the departing high saw it, and the
connected remainder of that departure would put a release in it. -/
theorem fixed_trace (path : ReflTransGen (P.Move G r K b) s t)
    (vf : v ∈ fixed G t b) (off : v ∉ C) (cf : C ⊆ fixed G t b)
    (cl : Closed G ((t b).erase v) C) : Closed G ((s b).erase v) C := by
  classical
  induction path with
  | refl => exact cl
  | @tail a d path e ih =>
    obtain ⟨I,dec,U,i,k,h,rfl,next⟩ := e
    have back := fixed_sub m sel (ReflTransGen.single (show P.Move G r K b a
      (exchange a b i k) from ⟨I,dec,U,i,k,h,rfl,next⟩))
    have old := back vf
    apply ih old (cf.trans back)
    intro u uc l lv ul
    by_cases li : l = i
    case neg =>
      exact cl u uc l (mem_erase.mpr ⟨(mem_erase.mp lv).1,by
        simp [exchange,li,(mem_erase.mp lv).2]⟩) ul
    subst l
    obtain ⟨j,rj,ij⟩ := h.mate
    have jv : j ≠ v := fun eq => (mem_filter.mp old).2 (eq ▸ rj)
    have us := (mem_filter.mp (back (cf uc))).1
    have sub : (U.erase i).erase v ⊆ (exchange a b i k b).erase v := by
      apply erase_subset_erase
      intro q hq
      simp [exchange,(mem_erase.mp hq).1,h.witness.sub (mem_erase.mp hq).2]
    have vi : v ≠ i := (mem_erase.mp lv).1.symm
    have conn : ConnOn I ((U.erase i).erase v) := by
      by_cases vu : v ∈ U
      · exact low_connected m (h.cur.1.1.1 b).1 h.witness h.mem vu vi (mem_filter.mp old).2
      rw [erase_eq_of_notMem (fun hv => vu (mem_of_mem_erase hv))]
      exact h.witness.critical.two_connected.2 i h.mem
    have uv : u ≠ v := fun eq => off (eq ▸ uc)
    have hit : ¬ Disjoint C ((U.erase i).erase v) := not_disjoint_iff.mpr
      ⟨u,uc,mem_erase.mpr ⟨uv,mem_erase.mpr ⟨ul.ne,(h.all_contacts m us ul.symm).1⟩⟩⟩
    have jc := conn_in_closed conn h.witness.edges sub cl hit
      (mem_erase.mpr ⟨jv,mem_erase.mpr ⟨ij.ne.symm,(h.all_contacts m rj.1 ij).1⟩⟩)
    exact ((mem_filter.mp (back (cf jc))).2 rj).elim


/-- Even if the rest of the old support was disturbed, every old
neighbour still here is compulsory at a shared fixed vertex. -/
theorem fixed_keeps (home : (P.chosen G r).current K s)
    (cur : (P.chosen G r).current K t) (path : ReflTransGen (P.Move G r K b) s t)
    (j : Witness G (s b) J W) (f : Witness G (t b) F T)
    (vw : v ∈ W) (vt : v ∈ T) (vf : v ∈ fixed G t b)
    (zt : z ∈ t b) (seen : z ∈ W ∨ Release G (t b) z) (vz : G.Adj v z) : z ∈ T := by
  classical
  by_contra no
  obtain ⟨_,_,D,dd,zd,only⟩ := pendant_of_missed m cur.1.1.1 f vt vf zt vz no
  obtain ⟨sub,tree,cl⟩ := mem_counted.mp dd
  have fix : D ⊆ fixed G t b := by
    intro u ud
    refine mem_filter.mpr ⟨mem_of_mem_erase (sub ud),fun ru => ?_⟩
    obtain ⟨l,ld,vl,ne⟩ := double_contact m (cur.1.1.1 b).1 (f.sub vt) ru dd ud z
    exact ne (only l ld vl)
  have zw := seen.resolve_right (mem_filter.mp (fix zd)).2
  have off : v ∉ D := fun h => notMem_erase _ _ (sub h)
  have old : D ∈ counted G ((s b).erase v) := by
    refine mem_counted.mpr ⟨?_,tree,fixed_trace m sel path vf off fix cl⟩
    intro u ud
    exact mem_erase.mpr ⟨(mem_erase.mp (sub ud)).1,
      (mem_filter.mp (fixed_sub m sel path (fix ud))).1⟩
  exact disjoint_left.mp (j.remainder (home.1.1.1 b).1 (m.degree_le _) vw old)
    zd (mem_erase.mpr ⟨vz.ne.symm,zw⟩)

#print axioms fixed_keeps
end ThreeEdges.Support.Policy
