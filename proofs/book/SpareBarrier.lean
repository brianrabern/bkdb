import FixedTrace

/-! # What the unused replacements forbid

A parked vertex has to occur on this side somewhere in the sink. This
is why a path to it cannot disappear into a one-edge attachment.
-/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition Relation
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t : Sides V} {b : Bool}
    {v z x y w : V} {M T Q R D U : Finset V} {K : Holds V}
    {F : SimpleGraph V}

/-- In each fixed component of M there is a contact of a parked vertex
missed by a member here. The component need never have been in a witness. -/
def Guarded (G : SimpleGraph V) (M R Q : Finset V) :=
  ∀ Z ⊆ M, Z.Nonempty → ∃ z ∈ Z,
    ((∃ q ∈ Q, G.Adj q z) ∧ ∃ i ∈ R, ¬ G.Adj i z) ∨ ∃ u ∈ M \ Z, G.Adj z u

/-- Include the fixed appendages of T when following a path. -/
private def Near (G : SimpleGraph V) [DecidableRel G.Adj] (t : Sides V)
    (b : Bool) (T : Finset V) (z : V) :=
  z ∈ T ∨ ∃ v ∈ T, v ∈ fixed G t b ∧ ∃ C ⊆ fixed G t b,
    v ∉ C ∧ Closed G ((t b).erase v) C ∧ z ∈ C

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (a : P.Domain G r K b D U s) (sink : Sink (P.Move G r K b) s)
    (path : ReflTransGen (P.Move G r K b) s t) (f : Witness G (t b) F T)
include m

private theorem Near.step (cur : (P.chosen G r).current K t)
    (j : Witness G (t b) F T) (h : Near G t b T v) (vf : v ∈ fixed G t b)
    (zt : z ∈ t b) (vz : G.Adj v z) : Near G t b T z := by
  classical
  by_cases yes : z ∈ T
  · exact .inl yes
  right
  rcases h with vt | ⟨u,ut,uf,C,cf,off,cl,vc⟩
  · obtain ⟨_,_,C,k,zc,only⟩ := pendant_of_missed m cur.1.1.1 j vt vf zt vz yes
    obtain ⟨sub,_,cl⟩ := mem_counted.mp k
    refine ⟨v,vt,vf,C,?_,fun h => notMem_erase _ _ (sub h),cl,zc⟩
    intro u uc
    refine mem_filter.mpr ⟨mem_of_mem_erase (sub uc),fun ru => ?_⟩
    obtain ⟨l,lc,vl,ne⟩ := double_contact m (cur.1.1.1 b).1 (j.sub vt) ru k uc z
    exact ne (only l lc vl)
  exact ⟨u,ut,uf,C,cf,off,cl,cl v vc z (mem_erase.mpr ⟨fun e => yes (e.symm ▸ ut),zt⟩) vz⟩

/-- A witness meeting a fixed component contains every release
touching that component, even through arbitrarily many fixed vertices. -/
theorem fixed_contact (cur : (P.chosen G r).current K t)
    (j : Witness G (t b) F T) (fc : M ⊆ fixed G t b) (conn : ConnOn G M)
    (vm : v ∈ M) (vt : v ∈ T) (zm : z ∈ M) (e : G.Adj z x)
    (rx : Release G (t b) x) : x ∈ T := by
  classical
  have chain (u) (h : ReflTransGen (fun a b => G.Adj a b ∧ b ∈ M) v u) :
      u ∈ M ∧ Near G t b T u := by
    induction h with
    | refl => exact ⟨vm,.inl vt⟩
    | tail _ k ih => exact ⟨k.2,Near.step m cur j ih.2 (fc ih.1)
        (mem_filter.mp (fc k.2)).1 k.1⟩
  rcases Near.step m cur j (chain _ (conn v vm z zm)).2 (fc zm) rx.1 e with
    h | ⟨_,_,_,_,sub,_,_,h⟩
  · exact h
  exact ((mem_filter.mp (sub h)).2 rx).elim

include sel a sink path f
/-- A fixed component guarded by parked names misses both the witness
and the fixed neighbourhood of the witness. -/
theorem Domain.barrier (row : R ⊆ U) (pool : Q ⊆ U)
    (visits : ∀ q ∈ Q, ∃ u, ReflTransGen (P.Move G r K b) s u ∧ q ∈ u b)
    (guarded : Guarded G M R Q) (ms : M ⊆ fixed G s b)
    (here : R ⊆ t b) (off : Disjoint Q (t b)) :
    Disjoint M T ∧ ∀ v ∈ T, v ∈ fixed G t b → ∀ z ∈ M, ¬ G.Adj v z := by
  classical
  let d := a.along m sel path
  have fix (z) (h : z ∈ M) := (fixed_eq m sel sink path).ge (ms h)
  have no : ∀ z ∈ M, ¬ Near G t b T z := by
    intro u um near
    obtain ⟨z,h,k⟩ := guarded (M.filter (Near G t b T)) (filter_subset ..)
      ⟨u,mem_filter.mpr ⟨um,near⟩⟩
    obtain ⟨zm,zn⟩ := mem_filter.mp h
    rcases k with ⟨⟨q,hq,qz⟩,i,ir,miss⟩ | ⟨l,lh,zl⟩
    · rcases zn with zt | ⟨v,_,vf,C,cf,vc,cl,zc⟩
      · have away := ((d.cur.1.1.1 b).2 q).resolve_left (Finset.disjoint_left.mp off hq)
        have tr := d.trial m sel (row ir) (here ir) (pool hq) away
        have ne : z ≠ i := fun eq => (mem_filter.mp (fix z zm)).2 (eq.symm ▸ tr.rel)
        exact miss (tr.sees m sel f zt ne qz)
      obtain ⟨p,reach,qp⟩ := visits q hq
      have back := (sink _ reach).trans path
      have closed := fixed_trace m sel back vf vc cf cl
      have rq := (a.along m sel reach).release _ (pool hq) qp
      have neq : q ≠ v := fun eq =>
        (mem_filter.mp (fixed_sub m sel back vf)).2 (eq ▸ rq)
      have qc := closed z zc q (mem_erase.mpr ⟨neq,qp⟩) qz.symm
      exact (mem_filter.mp (fixed_sub m sel back (cf qc))).2 rq
    obtain ⟨lm,notin⟩ := mem_sdiff.mp lh
    exact notin (mem_filter.mpr ⟨lm,Near.step m d.cur f zn (fix z zm) (mem_filter.mp (fix l lm)).1 zl⟩)
  exact ⟨Finset.disjoint_left.mpr fun _ h hz => no _ h (.inl hz),
    fun _ vt vf _ zm vz => no _ zm (Near.step m d.cur f (.inl vt) vf (mem_filter.mp (fix _ zm)).1 vz)⟩

#print axioms Domain.barrier
end ThreeEdges.Support.Policy
