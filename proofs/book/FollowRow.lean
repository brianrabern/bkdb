import Pendant

/-! # Following a row through arbitrary moves

A row need not be closed under moves. Enlarge it whenever one of its
members leaves. The enlargement works back at the starting position too. -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition Relation
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t : Sides V} {b : Bool}
    {x w y z : V} {D U R : Finset V} {K : Holds V}

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
include m sel

theorem Domain.enlarge (a : P.Domain G r K b D U s)
    (tr : P.Trial G r K s b x w) (xu : x ∈ U) :
    P.Domain G r K b D (insert w U) s := by
  have cs := a.cur.1.1
  have ct := tr.next.1.1
  have keep {i E} (e : P.has G r i E) (xe : x ∈ E) : w ∈ E := by
    have key := same_visit sel.best cs tr.rel.1 (mem_anchors.mp tr.hit).1 ct i
    exact (mem_key.mp (key.ge (mem_key.mpr ⟨e,xe⟩))).2
  have un : (w,!b) ∉ K := by
    intro h
    have k := tr.next.2 _ _ h
    have ne : (!b) ≠ b := by cases b <;> decide
    simp [exchange,ne,(mem_anchors.mp tr.hit).2.ne.symm] at k
  refine ⟨a.cur,?_,?_,?_⟩
  · rcases a.roster with ⟨pl,n⟩ | ⟨E,e,d,all⟩
    · have mob := (mobile_iff m sel.best cs tr.rel).mpr ⟨pl _ xu,D,n _ xu⟩
      have clear := return_clear cs ct mob.1 tr.out
      have rw := (tr.reverse m).rel
      have pw := player_of_mobile m sel.best ct
        (mobile_of_clear m sel.best sel.backed ct rw clear) rw
      obtain ⟨h,xd⟩ := name_spec (n _ xu)
      have nw := pw.only sel.best ⟨sel.best.1,rfl⟩ h (keep h xd)
      simp only [Bool.not_not] at nw
      apply Or.inl
      constructor
      · intro v hv
        rcases mem_insert.mp hv with rfl | k
        · exact pw
        exact pl _ k
      intro v hv
      rcases mem_insert.mp hv with rfl | k
      · exact nw
      exact n _ k
    refine .inr ⟨E,e,d,?_⟩
    intro v hv
    rcases mem_insert.mp hv with rfl | k
    · obtain ⟨big,xe,xd⟩ := all _ xu
      have cx : Completes G (anchors G (s (!b)) x) x := fun _ h => (mem_anchors.mp h).2
      exact ⟨big.five m ((tr.rel.face m cs.1).four.insert cx)
        (mem_insert_self ..) (mem_insert_of_mem tr.hit),keep e xe,keep d xd⟩
    exact all _ k
  · intro v hv
    rcases mem_insert.mp hv with rfl | k
    · exact un
    exact a.loose _ k
  intro v hv vs
  exact a.release _ ((mem_insert.mp hv).resolve_left (fun e => tr.out (e ▸ vs))) vs

/-- No restriction on intervening exchanges or their witnesses. -/
theorem Domain.follow (a : P.Domain G r K b D U s)
    (path : ReflTransGen (P.Move G r K b) s t) :
    ∃ R, U ⊆ R ∧ P.Domain G r K b D R t ∧ (U ∩ s b).card ≤ (R ∩ t b).card := by
  induction path with
  | refl => exact ⟨U,Subset.rfl,a,le_rfl⟩
  | @tail i j _ e ih =>
    obtain ⟨L,sub,d,num⟩ := ih
    have step := ReflTransGen.single e
    obtain ⟨J,dec,W,x,w,h,rfl,next⟩ := e
    have tr : P.Trial G r K i b x w :=
      ⟨d.cur,h.source m,h.movable,h.hit,next⟩
    by_cases xl : x ∈ L
    · refine ⟨insert w L,sub.trans (subset_insert ..),
        (d.enlarge m sel tr xl).along m sel step,num.trans ?_⟩
      have hx := mem_inter.mpr ⟨xl,tr.rel.1⟩
      have inc : insert w ((L ∩ i b).erase x) ⊆ insert w L ∩ exchange i b x w b := by
        simp only [exchange,↓reduceIte]
        exact subset_inter (insert_subset_insert _ ((erase_subset ..).trans inter_subset_left))
          (insert_subset_insert _ (erase_subset_erase _ inter_subset_right))
      have n := card_le_card inc
      rw [card_insert_of_notMem (fun k => tr.out (mem_inter.mp (mem_of_mem_erase k)).2),
        card_erase_add_one hx] at n
      exact n
    refine ⟨L,sub,d.along m sel step,num.trans (card_le_card ?_)⟩
    intro v hv
    obtain ⟨vl,vi⟩ := mem_inter.mp hv
    simp only [exchange,↓reduceIte]
    exact mem_inter.mpr ⟨vl,mem_insert_of_mem (mem_erase.mpr ⟨fun e => xl (e ▸ vl),vi⟩)⟩

#print axioms Domain.follow
end ThreeEdges.Support.Policy
