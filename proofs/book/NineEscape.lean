import NoBridgeAfter

/-! # At a stationary nine one trial clears the whole old witness -/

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

variable (m : Reverse.Minimum G) (cur : (P.chosen G r).current K s)
    (j : Witness G (s b) J W) (none : slack G (s b) J W = ∅)
include m cur j none

theorem quiet_high (vw : v ∈ W) (rv : Release G (s b) v) : HighAt J W v := by
  classical
  have ne : degIn J W v ≠ 4 := fun e => notMem_empty v
    (none.le (mem_filter.mpr ⟨mem_filter.mpr ⟨vw,e⟩,rv⟩))
  have := j.critical.min_degree vw
  have := capJ m cur j v vw
  exact ⟨vw,by omega⟩

theorem quiet_boundary (u) (uw : u ∈ W) (v) (vs : v ∈ s b) (e : G.Adj u v) (out : v ∉ W) :
    ∃ C ∈ counted G ((s b).erase u), v ∈ C ∧ Disjoint C W ∧
      ∀ z ∈ C, G.Adj u z → z = v := by
  classical
  have p := (cur.1.1.1 b).1
  have fixed : ¬ Release G (s b) u := fun ru =>
    out (mem_anchors.mp ((j.saturated p (m.degree_le _) uw (quiet_high m cur j none uw ru).2.ge).2.2.1.ge
      (mem_anchors.mpr ⟨vs,e⟩))).1
  obtain ⟨_,_,C,k,vc,only⟩ := pendant_of_missed m cur.1.1.1 j uw
    (mem_filter.mpr ⟨j.sub uw,fixed⟩) vs e out
  exact ⟨C,k,vc,Finset.disjoint_left.mpr fun z zc zw =>
    Finset.disjoint_left.mp (j.remainder p (m.degree_le _) uw k) zc
      (mem_erase.mpr ⟨(mem_erase.mp ((mem_counted.mp k).1 zc)).1,zw⟩),only⟩

/-- A second critical witness on the same side has equal or disjoint support. -/
theorem quiet_unique (f : Witness G (s b) F U) (hit : ¬ Disjoint W U) : U = W := by
  have inc : U ⊆ W := by
    by_cases eq : U ⊆ W
    · exact eq
    obtain ⟨p,pw,pu⟩ := not_disjoint_iff.mp hit
    obtain ⟨q,qu,qo⟩ := not_subset.mp eq
    obtain ⟨v,vu,vo⟩ := exists_mem_notMem_of_card_lt_card
      (show ({p,q} : Finset V).card < U.card from lt_of_le_of_lt card_le_two
        (by have := f.large (cur.1.1.1 b).1.left; omega))
    simp only [mem_insert,mem_singleton,not_or] at vo
    have h := enclosed (quiet_boundary m cur j none) f.critical (capJ m cur f v vu)
      f.edges ((erase_subset v U).trans f.sub)
      (not_disjoint_iff.mpr ⟨p,pw,mem_erase.mpr ⟨Ne.symm vo.1,pu⟩⟩)
    exact (qo (h (mem_erase.mpr ⟨Ne.symm vo.2,qu⟩))).elim
  exact by_contra fun ne => f.critical.bad (j.critical.proper inc
    (fun _ hu _ hv e => induced_of_slack m cur j (by simp [none]) (inc hu) (inc hv)
      (f.edges e)) (.inl ne))

omit cur in
theorem nine_escape (sel : P.Selected G r K) (nine : W.card = 9)
    (d : LowTriangle J W T x y) (t : P.Trial G r K s b x w)
    (f : Witness G (exchange s b x w b) F U) : Disjoint W U := by
  classical
  have old (u) (hu : u ∈ U) (ne : u ≠ w) : u ∈ (s b).erase x := by
    have := f.sub hu
    simpa [exchange,ne] using this
  by_contra hit
  have wu : w ∈ U := by
    by_contra absent
    have eq := quiet_unique m t.cur j none
      (show Witness G (s b) F U from ⟨fun v hv => mem_of_mem_erase
        (old v hv (fun a => absent (a ▸ hv))),f.edges,f.critical⟩) hit
    exact notMem_erase x _ (old x (eq.ge d.hx) (mem_anchors.mp t.hit).2.ne)
  have cap := capJ m t.next f _ wu
  obtain ⟨p,pw,pu⟩ := not_disjoint_iff.mp hit
  have inside := enclosed (quiet_boundary m t.cur j none) f.critical cap f.edges
    (fun v hv => mem_of_mem_erase (old _ (mem_erase.mp hv).2 (mem_erase.mp hv).1))
    (not_disjoint_iff.mpr ⟨p,pw,mem_erase.mpr ⟨fun e => t.out (e ▸ j.sub pw),pu⟩⟩)
  have miss : ∃ z ∈ T, ¬ G.Adj w z := by
    by_contra! all
    have tri : G.IsNClique 3 T := ⟨fun _ h _ k ne => j.edges (d.clique _ h _ k ne),d.size⟩
    have a : Face G (s b) (insert x T) := by
      refine ⟨insert_subset t.rel.1 (fun _ i => j.sub (mem_filter.mp (d.low i)).1),
        tri.insert (fun _ i => j.edges (d.first _ i)),w,?_⟩
      intro z hz
      rcases mem_insert.mp hz with rfl | i
      · exact (mem_anchors.mp t.hit).2.symm
      exact all _ i
    exact exposed m sel t.cur j nine none d a (mem_insert_self ..)
  obtain ⟨z,zt,no⟩ := miss
  obtain ⟨c,bound,good⟩ := j.critical.edge x d.hx z (mem_filter.mp (d.low zt)).1 (d.first _ zt)
  let g (v : V) := if v = w then x else v
  have sub {v} (hv : v ∈ U) : g v ∈ W := by
    unfold g
    split
    · exact d.hx
    next ne => exact inside (mem_erase.mpr ⟨ne,hv⟩)
  have edge {u v} (hu : u ∈ U) (hv : v ∈ U) (e : F.Adj u v) : G.Adj (g u) (g v) := by
    unfold g
    split_ifs with a b b
    · exact (e.ne (a.trans b.symm)).elim
    · exact t.sees m sel j (inside (mem_erase.mpr ⟨b,hv⟩)) (mem_erase.mp (old _ hv b)).1 (a ▸ f.edges e)
    · exact (t.sees m sel j (inside (mem_erase.mpr ⟨a,hu⟩)) (mem_erase.mp (old _ hu a)).1
        (b ▸ (f.edges e).symm)).symm
    exact f.edges e
  have avoid {u v} (hu : u ∈ U) (e : F.Adj u v) (a : g u = x) (k : g v = z) : False := by
    have uw : u = w := by_contra fun ne => (mem_erase.mp (old _ hu ne)).1 (by simpa [g,ne] using a)
    have ne := e.ne.symm.trans_eq uw
    have vz : v = z := by simpa [g,ne] using k
    exact no (uw ▸ vz ▸ f.edges e)
  apply f.critical.bad
  refine ⟨fun v => c (g v),fun _ i => bound _ (sub i),fun u hu v hv e =>
    good _ (sub hu) _ (sub hv) (deleteEdges_adj.mpr ⟨induced_of_slack m t.cur j
      (by simp [none]) (sub hu) (sub hv) (edge hu hv e),?_⟩)⟩
  intro eq
  rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp eq) with ⟨a,k⟩ | ⟨a,k⟩
  · exact avoid hu e a k
  exact avoid hv e.symm k a

#print axioms nine_escape
end ThreeEdges.Support.Policy
