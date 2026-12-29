import PrivateRepair

/-! # Every component in a test meets its own candidate -/
namespace ThreeEdges.Support.Policy.Offer
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition BK9.V3.Static Palette Relation
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {K : Holds V} {Y W D A C : Finset V} {w i j z u : V}
    {o : P.Offer G r K s b w W}

variable (o) (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (p : P.BestPaint G r K s b Y) (blank : o.high ∈ s b \ Y)
include m sel in
private theorem compare_degrees (hi : i ∈ o.options) (z : V) :
    degIn G (o.atOption i b) z + (if G.Adj z o.high then 1 else 0) =
      degIn G (s b) z + (if G.Adj z i then 1 else 0) := by
  unfold atOption
  split
  next e => rw [e]
  next n => exact ((o.sibling i ((mem_insert.mp hi).resolve_left n)).move_data m sel).1.step_degree m z

namespace Test
variable {o} (h : o.Test Y i D)
include m sel p h

private theorem hit (zd : z ∈ D) (comp : Component G (fixed G s b) C) (zc : z ∈ C) :
    ∃ a ∈ C, G.Adj a i := by
  have other : ∃ j ∈ o.options, i ≠ j := by
    by_cases e : i = o.high
    · exact ⟨w,mem_insert_of_mem o.spare,fun eq => o.away ((eq.symm.trans e).symm ▸ o.ready.here o.hrow)⟩
    exact ⟨o.high,mem_insert_self ..,e⟩
  obtain ⟨j,hj,n⟩ := other
  have fi := h.full m sel p zd
  have miss : ¬ Disjoint C (P.holes G r K (o.atOption j) b) := by
    intro dis
    have fj : o.fullAt j z := by
      intro B k zb
      rwa [k.unique comp zb zc]
    exact n (o.unique_full fi h.option fj hj (h.parts zd).1 (h.parts zd).2.2)
  obtain ⟨a,ac,ah⟩ := not_disjoint_iff.mp miss
  have no := Finset.disjoint_left.mp (fi C comp zc) ac
  have path := o.path m sel h.option
  have less := degree_plus_hole m sel (sink_again p.sink path)
    ((p.sink _ path).trans (o.path m sel hj)) ((fixed_eq m sel p.sink path).ge (comp.sub ac))
  rw [ite_eq_right no,ite_eq_left ah] at less
  refine ⟨a,ac,?_⟩
  have e := o.compare_degrees m sel h.option a
  have g := o.compare_degrees m sel hj a
  by_contra out
  rw [ite_eq_right out] at e
  omega

include blank
/-- The path to a contact cannot escape into a one-edge attachment
and come back somewhere else. -/
theorem contact (sub : A ⊆ D) (pos : A.Nonempty) (closed : Closed G D A) :
    0 < degIn G A i := by
  obtain ⟨z,za⟩ := pos
  obtain ⟨C,k,zc⟩ := component_exists G (h.parts (sub za)).2.1
  obtain ⟨a,ac,e⟩ := h.hit m sel p (sub za) k zc
  obtain ⟨cur,_,_,ri,_⟩ := o.option_data m sel p blank h.option
  obtain ⟨J,T,f,t,eq⟩ := h.support
  let X := o.atOption i b
  have same := fixed_eq m sel p.sink (o.path m sel h.option)
  have cf := k.sub.trans same.ge
  have there (v) (vc : v ∈ C) : v ∈ X := (mem_filter.mp (cf vc)).1
  have keep (v) (va : v ∈ A) (u) (uc : u ∈ C) (edge : G.Adj v u) (ut : u ∈ T) :
      u ∈ A := by
    have ne : u ≠ i := fun e => (mem_filter.mp (cf uc)).2 (e.symm ▸ ri)
    apply closed _ va _ _ edge
    apply eq.ge
    refine mem_sdiff.mpr ⟨ut,?_⟩
    intro uin
    exact h.border (sub va) ((mem_insert.mp uin).resolve_left ne) edge (k.sub uc)
  have chain (v) (path : ReflTransGen (fun l r => G.Adj l r ∧ r ∈ C) z v) :
      v ∈ C ∧ (v ∈ A ∨ ∃ u ∈ A, ∃ B, B ∈ counted G (X.erase u) ∧ v ∈ B) := by
    induction path with
    | refl => exact ⟨zc,.inl za⟩
    | @tail y v _ edge ih =>
      obtain ⟨yv,vc⟩ := edge
      refine ⟨vc,?_⟩
      rcases ih.2 with ya|⟨u,ua,B,c,yb⟩
      · by_cases vt : v ∈ T
        · exact .inl (keep y ya v vc yv vt)
        have yt := (mem_sdiff.mp (eq.le (sub ya))).1
        obtain ⟨_,_,B,c,vb,_⟩ := pendant_of_missed m cur.1.1.1 f yt (cf ih.1) (there _ vc) yv vt
        exact .inr ⟨y,ya,B,c,vb⟩
      by_cases r : v = u
      · exact .inl (r.symm ▸ ua)
      exact .inr ⟨u,ua,B,c,(mem_counted.mp c).2.2 y yb v (mem_erase.mpr ⟨r,there _ vc⟩) yv⟩
  rcases (chain a (k.conn _ zc _ ac)).2 with hit|⟨u,ua,B,c,ab⟩
  · exact degIn_pos_iff.mpr ⟨a,hit,e.symm⟩
  have ut := (mem_sdiff.mp (eq.le (sub ua))).1
  have ne : i ≠ u := fun r => (mem_sdiff.mp (eq.le (sub ua))).2 (mem_insert.mpr (.inl r.symm))
  have ib := (mem_counted.mp c).2.2 _ ab i (mem_erase.mpr ⟨ne,ri.1⟩) e
  have it : i ∈ T := by
    by_contra miss
    have all : T ⊆ Y := fun v h => (mem_insert.mp (t h)).resolve_left (fun r => miss (r ▸ h))
    exact f.critical.bad (colOn_of_subgraph p.paint all (fun _ _ _ _ e => f.edges e))
  exact (Finset.disjoint_left.mp (f.remainder (cur.1.1.1 b).1 (m.degree_le _) ut c)
    ib (mem_erase.mpr ⟨ne,it⟩)).elim

#print axioms contact
end Test
end ThreeEdges.Support.Policy.Offer
