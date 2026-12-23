import Partition.TwoContact
import WingEdges

/-! # A353 v2 V §1. Uniqueness of the completion in the presence of an exit -/

namespace BK9.V3.Partition

open Finset

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {B H P R : Finset V} {x u p : V}

omit [Fintype V] [DecidableRel G.Adj] in
theorem Filled.completion (fill : Filled H B) (free : Free G B)
    (sub : P ⊆ B) (four : G.IsNClique 4 P) (hit : Completes G P u) : u ∈ H :=
  (fill u).resolve_right fun ub => free _ (insert_subset ub sub) (four.insert hit)

/-- The two conflicting cliques at an extra completion have a shared edge.
The second-five theorem first forces the completion to see x. -/
theorem extra_completion (m : Reverse.Minimum G) (four : G.IsNClique 4 P) (hp : p ∈ P)
    (xp : Completes G P x) (up : Completes G P u) (diff : u ≠ x)
    (other : G.IsNClique 4 R) (pr : Completes G R p) (ur : u ∈ R)
    (dis : Disjoint P R) (xr : x ∉ R) :
    G.Adj x u ∧ degIn G R x ≤ 1 := by
  have edge : G.Adj x u := by
    by_contra miss
    have outside : Disjoint (R.erase u) (P ∪ {u,x}) := by
      apply disjoint_left.mpr
      intro v hv hit
      obtain ⟨ne, vr⟩ := mem_erase.mp hv
      rcases mem_union.mp hit with vp | pair
      · exact disjoint_left.mp dis vp vr
      exact xr ((mem_singleton.mp ((mem_insert.mp pair).resolve_left ne)) ▸ vr)
    apply Tips.no_second_five m four diff (fun h => miss h.symm) up xp hp outside
    rw [insert_erase ur]
    exact other.insert pr
  have five := other.insert pr
  have six := (four.insert xp).insert (a := u) (by
    intro v hv
    rcases mem_insert.mp hv with rfl | vp
    · exact edge.symm
    exact up v vp)
  have inter : insert p R ∩ insert u (insert x P) = {p,u} := by
    ext v
    simp only [mem_inter, mem_insert, mem_singleton]
    have s : v ∈ P → v ∉ R := fun a => disjoint_left.mp dis a
    grind
  have two : (insert p R ∩ insert u (insert x P)).card = 2 := by
    rw [inter,card_pair (up p hp).ne.symm]
  refine ⟨edge, ?_⟩
  have sub : anchors G R x ⊆ {u} := by
    intro v hv
    obtain ⟨vr,adj⟩ := mem_anchors.mp hv
    apply mem_singleton.mpr
    by_contra ne
    have vout : v ∈ insert p R \ insert u (insert x P) :=
      mem_sdiff.mpr ⟨mem_insert_of_mem vr, fun hit =>
        disjoint_right.mp dis vr ((mem_insert.mp ((mem_insert.mp hit).resolve_left ne)).resolve_left
          adj.ne.symm)⟩
    have xout : x ∈ insert u (insert x P) \ insert p R :=
      mem_sdiff.mpr ⟨mem_insert_of_mem (mem_insert_self _ _), fun hit =>
        xr ((mem_insert.mp hit).resolve_left (xp p hp).ne)⟩
    exact Tips.anticomplete_two m five six two vout xout adj.symm
  exact (card_le_card sub).trans (card_singleton _).le

variable {J : SimpleGraph V} [DecidableRel J.Adj] {W : Finset V}

theorem Witness.exit_unique (w : Witness G H J W) (h : Primary G H B)
    (fill : Filled H B) (m : Reverse.Minimum G) (hx : x ∈ W) (high : 5 ≤ degIn J W x)
    (mem : p ∈ anchors G B x) (exit : 0 < degIn G (B \ anchors G B x) p)
    (hit : Completes G (anchors G B x) u) : u = x := by
  by_contra diff
  obtain ⟨eq, _, saturation, four⟩ := w.saturated h (m.degree_le x) hx high
  obtain ⟨_, _, data⟩ := h.exit_data m.degree_le (w.sub hx) eq mem exit
  have uh := fill.completion h.right (filter_subset _ _) four hit
  have ur : u ∈ anchors G (H.erase x) p :=
    mem_anchors.mpr ⟨mem_erase.mpr ⟨diff,uh⟩,(hit p mem).symm⟩
  have dis : Disjoint (anchors G B x) (anchors G (H.erase x) p) :=
    h.disj.symm.mono (filter_subset _ _) (data.sub.trans (erase_subset _ _))
  obtain ⟨edge, one⟩ := extra_completion m four mem
    (fun _ hv => (mem_anchors.mp hv).2) hit diff data.four
    (fun _ hv => (mem_anchors.mp hv).2) ur dis
    (fun hv => notMem_erase _ _ (data.sub hv))
  have uw : u ∈ anchors J W x := by rw [saturation]; exact mem_anchors.mpr ⟨uh,edge⟩
  have two := w.two_contacts h (m.degree_le x) hx high data
    (not_disjoint_iff.mpr ⟨u,(mem_anchors.mp uw).1,ur⟩)
  omega

end BK9.V3.Partition
