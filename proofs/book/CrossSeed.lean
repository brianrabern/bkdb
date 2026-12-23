import CrossIndex

/-! # Keep a maximum set of represented clique sixes -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {x y w z : V} {R Q D E : Finset V}


noncomputable def sixes (G : SimpleGraph V) (s : Sides V) : Finset (Id V) := by
  classical
  exact univ.filter fun i => G.IsNClique 6 i.2 ∧ ∃ R, Face G (s i.1) R ∧ carrier G R = i.2

omit [DecidableRel G.Adj] in
private theorem entry : (b,D) ∈ sixes G s ↔
    G.IsNClique 6 D ∧ ∃ R, Face G (s b) R ∧ carrier G R = D := by
  classical
  simp [sixes]

/-- The policy can be read in every state of the family. -/
theorem seed_exists (init : Complete G s) :
    ∃ (P : Policy V) (r : Sides V), P.Best G r ∧ P.Backed G r ∧
      ∀ t, P.With G r t → P = required G t := by
  classical
  let choices := univ.filter (Complete G)
  obtain ⟨u,hu,top⟩ := exists_max_image choices (fun t => (sixes G t).card)
    ⟨s,mem_filter.mpr ⟨mem_univ _,init⟩⟩
  let A := required G u
  obtain ⟨r,br,save⟩ := A.best_exists (mem_filter.mp hu).2
  have keep {t} (ct : A.With G r t) {i E} (h : (i,E) ∈ sixes G u) :
      G.IsNClique 6 E ∧ A.has G t i E := by
    obtain ⟨cl,f⟩ := entry.mp h
    have mark : A i E := fun no => (by decide : (6:ℕ) ≠ 5) (cl.card_eq.symm.trans no.1)
    exact ⟨cl,With.transfer ⟨br.1,rfl⟩ ct (save i E cl.isClique ⟨mark,f⟩)⟩
  refine ⟨A,r,br,?_,?_⟩
  · intro i D no
    obtain ⟨_,Q,f,six,small⟩ := not_not.mp (show ¬ required G u i D from no)
    exact ⟨_,(keep ⟨br.1,rfl⟩ (entry.mpr ⟨six,Q,f,rfl⟩)).2,small⟩
  intro t ct
  have sub : sixes G u ⊆ sixes G t := by
    rintro ⟨i,E⟩ h
    obtain ⟨six,hasE⟩ := keep ct h
    exact entry.mpr ⟨six,hasE.2⟩
  have eq := eq_of_subset_of_card_le sub (top t (mem_filter.mpr ⟨mem_univ _,ct.1⟩))
  funext i D
  have read (v : Sides V) : required G v i D ↔
      ¬ (D.card = 5 ∧ ∃ E, (!i,E) ∈ sixes G v ∧ (D ∪ E).card ≤ 8) := by
    unfold required
    apply not_congr
    apply and_congr_right
    intro _
    constructor
    · exact fun ⟨Q,f,c,h⟩ => ⟨_,entry.mpr ⟨c,Q,f,rfl⟩,h⟩
    rintro ⟨E,m,h⟩
    obtain ⟨six,Q,f,rfl⟩ := entry.mp m
    exact ⟨Q,f,six,h⟩
  exact propext ((read u).trans (by rw [eq]; exact (read t).symm))

omit [DecidableRel G.Adj] in
theorem read_support (h : support G R = (D : Set V)) : carrier G R = D := by
  ext v
  rw [mem_carrier]
  exact Set.ext_iff.mp h v

/-- If the opposite four has a second completion then either the
bare neighbour also completes it, or our own five was omitted. -/
theorem single (m : Reverse.Minimum G) (cs : Complete G s)
    (rx : Release G (s b) x) (ry : Release G (s b) y) (bare : Bare G x y)
    (a : Face G (s b) R) (xr : x ∈ R) (mark : required G s b (carrier G R))
    (small : ¬ Large G x) (cz : Completes G (anchors G (s (!b)) x) z) : z = x := by
  by_contra ne
  obtain ⟨w,wr⟩ := a.extendsTo
  have q := rx.face m cs
  have wq := opposite_mem cs a xr wr
  have cx : Completes G (anchors G (s (!b)) x) x := fun _ hv => (mem_anchors.mp hv).2
  have dis := (cs b).1.disj.mono a.sub q.sub
  have d : Double G R (anchors G (s (!b)) x) x w z :=
    ⟨⟨a.four,q.four,dis,xr,wq,cx,wr,small⟩,cz,ne⟩
  by_cases zr : z ∈ R
  · obtain ⟨lo,hi⟩ := d.supports m
    apply mark
    rw [read_support lo]
    refine ⟨(a.four.insert wr).card_eq,_,q,?_⟩
    rw [read_support hi]
    refine ⟨d.six m,?_⟩
    have inc := union_subset (insert_subset (mem_union_right R wq) subset_union_left)
      (insert_subset (mem_union_left _ zr) (insert_subset (mem_union_left _ xr) subset_union_right))
    have le := card_le_card inc
    rw [card_union_of_disjoint dis,a.four.card_eq,q.four.card_eq] at le
    exact le
  have yw : y ≠ w := fun e => Finset.disjoint_left.mp (cs b).1.disj ry.1
    (e.symm ▸ q.sub wq)
  have adj := ((d.twins m zr).2 y bare.1.ne.symm yw).mp bare.1
  have eq := (cs b).1.opp_coincide m.degree_le ry.1 ry.2 q.sub q.four wq adj.symm
  have cy : Completes G (anchors G (s (!b)) x) y := by
    rw [eq]
    exact fun _ hv => (mem_anchors.mp hv).2
  have three := q.four.erase_of_mem wq
  have sub := erase_subset w (anchors G (s (!b)) x)
  apply bare.2 _ ((three.insert (a := y) (fun _ h => cy _ (sub h))).insert (a := x) ?_)
    (mem_insert_self ..) (mem_insert_of_mem (mem_insert_self ..))
  intro v hv
  rcases mem_insert.mp hv with rfl | h
  · exact bare.1
  exact cx _ (sub h)

#print axioms single
#print axioms seed_exists
end ThreeEdges.Support.Policy
