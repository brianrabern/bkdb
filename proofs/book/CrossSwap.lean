import CrossFaces

/-! # An exchange preserves the two lists of carriers -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {x y w z : V} {R Q D E : Finset V}

open BK9.V3

theorem sees_other (m : Reverse.Minimum G)
    (a : Face G (s b) R) (xr : x ∈ R) (wr : Completes G R w)
    (q : Face G (s (!b)) Q) (wq : w ∈ Q) (cx : Completes G Q x)
    (dis : Disjoint R Q) (hz : z ∈ carrier G Q) (ne : z ≠ x) : G.Adj x z := by
  rcases mem_carrier.mp hz with hit | c
  · exact cx _ hit
  by_cases zr : z ∈ R
  · exact a.four.isClique xr zr ne.symm
  by_contra miss
  have sep : Disjoint (R.erase x) (Q ∪ {x,z}) := by
    apply Finset.disjoint_left.mpr
    intro v hv hit
    obtain ⟨diff,vr⟩ := mem_erase.mp hv
    rcases mem_union.mp hit with vq | pair
    · exact Finset.disjoint_left.mp dis vr vq
    exact zr ((mem_singleton.mp ((mem_insert.mp pair).resolve_left diff)) ▸ vr)
  apply Tips.no_second_five m q.four ne.symm miss cx c wq sep
  rw [insert_erase xr]
  exact a.four.insert wr

theorem cross_swap_of_common (m : Reverse.Minimum G) (br : P.Best G r) (cs : P.With G r s)
    (rx : Release G (s b) x)
    (a : Face G (s b) R) (xr : x ∈ R) (wr : Completes G R w)
    (all : ∀ S, Face G (s b) S → x ∈ S → Completes G S w) :
    P.With G r (exchange s b x w) := by
  let Q := anchors G (s (!b)) x
  have q := rx.face m cs.1
  have wq := opposite_mem cs.1 a xr wr
  have cx : Completes G Q x := fun _ hv => (mem_anchors.mp hv).2
  have dis := (cs.1 b).1.disj
  have good := (cs.1.swap_iff m.degree_le rx wq).mpr (cross_free m cs.1 rx a xr wr)
  have keep (i : Bool) (D : Finset V) (old : P.has G s i D) :
      P.has G (exchange s b x w) i D := by
    obtain ⟨mark,S,f,rfl⟩ := old
    refine ⟨mark,?_⟩
    by_cases e : i = b
    · subst i
      simp only [exchange,↓reduceIte]
      by_cases hit : x ∈ S
      · have ws := all S f hit
        refine ⟨_,f.replace ws hit,unchanged f ws
          (mutual_permission m (dis.mono f.sub q.sub) f.four q.four hit wq cx ws) ?_⟩
        intro v hv diff
        rcases mem_carrier.mp hv with h | h
        · exact ws _ h
        exact q.four.isClique wq (opposite_mem cs.1 f hit h) diff.symm
      exact ⟨S,⟨fun _ hv => mem_insert_of_mem (mem_erase.mpr
        ⟨fun e => hit (e ▸ hv),f.sub hv⟩),f.four,f.extendsTo⟩,rfl⟩
    have other : i = !b := Bool.eq_not_of_ne e
    subst i
    simp only [exchange,ite_eq_right e]
    by_cases hit : w ∈ S
    · have eq := rigid m.degree_le (cs.1 b).1 rx f.sub f.four (not_disjoint_iff.mpr ⟨w,hit,wq⟩)
      subst S
      exact ⟨_,q.replace cx wq,unchanged q cx
        (mutual_permission m (dis.mono a.sub q.sub).symm q.four a.four wq xr wr cx)
        (fun _ => sees_other m a xr wr q wq cx (dis.mono a.sub q.sub))⟩
    exact ⟨S,⟨fun _ hv => mem_insert_of_mem (mem_erase.mpr
      ⟨fun e => hit (e ▸ hv),f.sub hv⟩),f.four,f.extendsTo⟩,rfl⟩
  have grows : P.upper G s ⊆ P.upper G (exchange s b x w) := by
    intro p hp
    obtain ⟨D,h,sub⟩ := mem_upper.mp hp
    exact mem_upper.mpr ⟨_,keep _ D h,sub⟩
  exact ⟨good,(eq_of_subset_of_card_le grows
    ((cs.best br).2 _ good fun i D _ => keep i D)).symm.trans cs.2⟩

theorem cross_swap (m : Reverse.Minimum G) (br : P.Best G r) (cs : P.With G r s)
    (rx : Release G (s b) x) (bare : Bare G x y) (ys : y ∈ s b)
    (a : Face G (s b) R) (xr : x ∈ R) (wr : Completes G R w) :
    P.With G r (exchange s b x w) :=
  cross_swap_of_common m br cs rx a xr wr (fun _ f hit => common m cs.1 rx bare ys a xr wr f hit)

omit [Fintype V] [DecidableRel G.Adj] in
private theorem equal_visit {X : Finset V} (hx : x ∈ X) (hw : w ∉ X)
    (before : (D ∩ X).card = 4) (after : (D ∩ insert w (X.erase x)).card = 4) :
    x ∈ D ↔ w ∈ D := by
  have h : D ∩ insert w (X.erase x) =
      if w ∈ D then insert w ((D ∩ X).erase x) else (D ∩ X).erase x := by
    split <;> ext <;> simp <;> grind
  rw [h] at after
  by_cases hit : w ∈ D
  · rw [ite_eq_left hit,card_insert_of_notMem (fun e => hw (mem_inter.mp (mem_erase.mp e).2).2)] at after
    exact iff_of_true (by
      by_contra no
      rw [erase_eq_of_notMem (fun e => no (mem_inter.mp e).1),before] at after
      contradiction) hit
  rw [ite_eq_right hit] at after
  exact iff_of_false (fun xd => by
    rw [card_erase_of_mem (mem_inter.mpr ⟨xd,hx⟩),before] at after
    contradiction) hit

/-- All recorded carriers have four occupants before and after the swap. -/
theorem same_visit (br : P.Best G r) (cs : P.With G r s)
    (xs : x ∈ s b) (ws : w ∈ s (!b)) (ct : P.With G r (exchange s b x w)) (i : Bool) :
    P.key G r i w = P.key G r i x := by
  ext D
  rw [mem_key,mem_key]
  refine and_congr_right fun h => ?_
  have four {t} (ht : P.With G r t) : (D ∩ t i).card = 4 :=
    ((With.transfer ⟨br.1,rfl⟩ ht h).occupants (ht.1 i).1.left).1.four.card_eq
  have e := four ct
  have dis := (cs.1 b).1.disj
  by_cases eq : i = b
  · subst i
    simp only [exchange,↓reduceIte] at e
    exact (equal_visit xs (Finset.disjoint_right.mp dis ws) (four cs) e).symm
  have other : i = !b := Bool.eq_not_of_ne eq
  subst i
  simp only [exchange,ite_eq_right eq] at e
  exact equal_visit ws (Finset.disjoint_left.mp dis xs) (four cs) e

#print axioms cross_swap
#print axioms same_visit
end ThreeEdges.Support.Policy
