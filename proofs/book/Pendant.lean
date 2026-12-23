import Motion

/-! # One-edge attachments are the only obstruction to closure -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {x y w z : V} {R Q D E : Finset V}
open BK9.V3
variable {J : SimpleGraph V} [DecidableRel J.Adj] {W X Y C T : Finset V}
    {K : Holds V} {u v : V}


open Relation
variable {t : Sides V}

/-- The tree is a component after deleting v. Its only contact with v
is z. We only need attachments at fixed vertices. -/
def Pendant (G : SimpleGraph V) [DecidableRel G.Adj] (s : Sides V)
    (b : Bool) (v z : V) :=
  v ∈ fixed G s b ∧ G.Adj v z ∧ ∃ C ∈ counted G ((s b).erase v),
    z ∈ C ∧ ∀ u ∈ C, G.Adj v u → u = z

theorem pendant_of_missed (m : Reverse.Minimum G) (c : Complete G s)
    (j : Witness G (s b) J W) (vw : v ∈ W) (f : v ∈ fixed G s b)
    (zs : z ∈ s b) (e : G.Adj v z) (out : z ∉ W) : Pendant G s b v z := by
  classical
  have p := (c b).1
  refine ⟨f,e,?_⟩
  by_contra no
  have sub : insert z (anchors J W v) ⊆ anchors G ((s b).erase v) v := by
    refine insert_subset (mem_anchors.mpr ⟨mem_erase.mpr ⟨e.ne.symm,zs⟩,e⟩) ?_
    intro u h
    obtain ⟨uw,a⟩ := mem_anchors.mp h
    exact mem_anchors.mpr ⟨mem_erase.mpr ⟨a.ne.symm,j.sub uw⟩,j.edges a⟩
  have gain := paid (notMem_erase v (s b)) sub (by
    intro C h
    have hc := (mem_sdiff.mp h).1
    have extra : ∃ u ∈ C, G.Adj v u ∧ u ≠ z := by
      by_contra! only
      obtain ⟨u,hu,a⟩ := lost_touches h
      exact no ⟨C,hc,only u hu a ▸ hu,only⟩
    obtain ⟨u,hu,a,ne⟩ := extra
    refine ⟨u,hu,a,fun k => ?_⟩
    exact Finset.disjoint_left.mp (j.remainder p (m.degree_le _) vw hc) hu
      (anchors_subset_erase J W v ((mem_insert.mp k).resolve_left ne)))
  rw [insert_erase (j.sub vw),card_insert_of_notMem (fun k => out (mem_anchors.mp k).1)] at gain
  have lo := j.critical.min_degree vw
  unfold degIn at lo
  exact (mem_filter.mp f).2 ⟨j.sub vw,le_antisymm (p.saving (j.sub vw)) (by omega)⟩

theorem Pendant.absent (h : Pendant G s b v z) (m : Reverse.Minimum G)
    (c : Complete G s) (j : Witness G (s b) J W) : z ∉ W := by
  obtain ⟨_,_,C,hc,zc,_⟩ := h
  intro zw
  obtain ⟨sub,tree,cl⟩ := mem_counted.mp hc
  by_cases vw : v ∈ W
  · exact Finset.disjoint_left.mp (j.remainder (c b).1 (m.degree_le _) vw hc) zc
      (mem_erase.mpr ⟨(mem_erase.mp (sub zc)).1,zw⟩)
  have inc := conn_in_closed j.critical.two_connected.1 j.edges
    (show W ⊆ (s b).erase v from fun _ k => mem_erase.mpr ⟨fun e => vw (e ▸ k),j.sub k⟩)
    cl (not_disjoint_iff.mpr ⟨z,zc,zw⟩)
  have sparse := (tree.sparse inc ⟨z,zw⟩).1
  have lo := sum_le_sum (s := W) (fun _ h => j.lower h)
  rw [sum_const,smul_eq_mul] at lo
  unfold incidences at sparse
  omega

/-- A new attachment would trap the departing witness minus x and v.
That connected remainder contains the mate, which still releases. -/
theorem Pendant.before (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (move : P.Move G r K b s t) (h : Pendant G t b v z) : Pendant G s b v z := by
  classical
  have old := fixed_sub m sel (.single move) h.1
  obtain ⟨J,dec,W,x,w,d,rfl,next⟩ := move
  obtain ⟨fv,edge,C,hc,zc,only⟩ := h
  obtain ⟨sub,tree,cl⟩ := mem_counted.mp hc
  have vf := mem_filter.mp fv
  have no (u) (uc : u ∈ C) (ru : Release G (exchange s b x w b) u) : False := by
    obtain ⟨a,ac,va,diff⟩ := double_contact m (next.1.1.1 b).1 vf.1 ru hc uc z
    exact diff (only a ac va)
  have common : C ⊆ ((s b).erase x).erase v := by
    intro u uc
    obtain ⟨uv,k⟩ := mem_erase.mp (sub uc)
    simp only [exchange,↓reduceIte] at k
    exact mem_erase.mpr ⟨uv,(mem_insert.mp k).resolve_left
      (fun e => no w (e ▸ uc) (d.enters m next).1)⟩
  have shut : Closed G (((s b).erase x).erase v) C := by
    intro u hu a ha
    apply cl _ hu
    simp only [exchange,↓reduceIte]
    exact mem_erase.mpr ⟨(mem_erase.mp ha).1,mem_insert_of_mem (mem_of_mem_erase ha)⟩
  have low := (mem_filter.mp old).2
  have j := d.witness
  have conn : ConnOn J ((W.erase x).erase v) := by
    by_cases vw : v ∈ W
    · exact low_connected m (d.cur.1.1.1 b).1 j d.mem vw (fun e => low (e.symm ▸ d.source m)) low
    rw [erase_eq_of_notMem (fun k => vw (mem_of_mem_erase k))]
    exact j.critical.two_connected.2 x d.mem
  refine ⟨old,edge,C,mem_counted.mpr ⟨common.trans (erase_subset_erase _ (erase_subset ..)),tree,?_⟩,
    zc,only⟩
  intro u uc a ha ua
  by_cases eq : a = x
  · subst a
    obtain ⟨uv,k⟩ := mem_erase.mp (common uc)
    have uw := (d.all_contacts m (mem_of_mem_erase k) ua.symm).1
    have inc := conn_in_closed conn j.edges (erase_subset_erase _ (erase_subset_erase _ j.sub))
      shut (not_disjoint_iff.mpr ⟨u,uc,mem_erase.mpr ⟨uv,mem_erase.mpr ⟨(mem_erase.mp k).1,uw⟩⟩⟩)
    obtain ⟨y,ry,xy⟩ := d.mate
    have yw := (d.all_contacts m ry.1 xy).1
    have yc := inc (mem_erase.mpr ⟨fun e => low (e ▸ ry),mem_erase.mpr ⟨xy.ne.symm,yw⟩⟩)
    exact (no y yc (d.persists m sel next ry xy.ne.symm)).elim
  exact shut u uc a (mem_erase.mpr ⟨(mem_erase.mp ha).1,
    mem_erase.mpr ⟨eq,mem_of_mem_erase ha⟩⟩) ua

#print axioms pendant_of_missed
#print axioms Pendant.absent
#print axioms Pendant.before
end ThreeEdges.Support.Policy
