import OreResidue
import PairDegrees

/-! # Suppressing one four preserves every other original four -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {x y w z : V} {R Q D E : Finset V}
open BK9.V3
variable {J : SimpleGraph V} [DecidableRel J.Adj] {W X Y C T : Finset V}
    {K : Holds V} {u v : V}

variable {A B L U : Finset V} {a c : V} {F : SimpleGraph V} [DecidableRel F.Adj]


def CoveredByFours (J : SimpleGraph V) (W U : Finset V) :=
  ∀ u ∈ U, ∃ x y L T, OrderedShores J W L T x y ∧ T.card = 4 ∧ u ∈ T ∧ T ⊆ U

section
variable (h : CriticalOn J W) (cap : ∀ v ∈ W, degIn J W v ≤ 5)
    (p : OrderedShores J W L T x y) (four : T.card = 4)
include h p four

omit [Fintype V] [DecidableRel J.Adj] in
theorem split_five : FiveOreOn (foldGraph J W T x) (insert x T) := by
  classical
  have size : (insert x T).card = 5 := by rw [card_insert_of_notMem p.x_not,four]
  exact .five size ((p.split_critical h).five_clique size)

omit [Fintype V] [DecidableRel J.Adj] in
theorem detachable_clique : CliqueOn J T := by
  classical
  have size : (insert x T).card = 5 := by rw [card_insert_of_notMem p.x_not,four]
  have cl := (p.split_critical h).five_clique size
  exact fun u hu v hv ne => ((p.ore_join h).interior _ hu _ hv).mp
    (cl _ (mem_insert_of_mem hu) _ (mem_insert_of_mem hv) ne)

include cap
omit four [Fintype V] in
theorem detachable_apart (q : OrderedShores J W R B a c) (size : B.card = 4)
    (bu : u ∈ B) (out : u ∉ T) : Disjoint T B := by
  apply Finset.disjoint_left.mpr
  intro v vt vb
  have uv := detachable_clique h q size u bu v vb (fun e => out (e.symm ▸ vt))
  have lo := interior_low h cap u ⟨_,_,_,_,q,size,bu⟩
  obtain ⟨_,_,_,_,hx,hy⟩ := boundary_count h p (cap _ p.hx) (cap _ p.hy)
  rcases p.boundary_vertex u (mem_sdiff.mpr ⟨q.rsub bu,out⟩) v vt uv with rfl | rfl <;> omega

omit [Fintype V] in
/-- The cut still separates. Its orientation is forced by the two
contacts on the four side, as the edge side would need three. -/
theorem keep_four (q : OrderedShores J W R B a c) (size : B.card = 4)
    (dis : Disjoint T B) :
    ∃ M, OrderedShores (J ⊔ edge x y) (insert x (insert y L)) M B a c := by
  classical
  let A := insert x (insert y L)
  let F := J ⊔ edge x y
  let M := A \ insert a (insert c B)
  have j := p.ore_join h
  have crit : CriticalOn F A := p.edge_critical h
  have bound : ∀ v ∈ A, degIn F A v ≤ 5 := (j.critical_caps crit (p.split_critical h) cap).1
  have side {v} (vw : v ∈ W) (out : v ∉ T) : v ∈ A := by
    rw [p.cover] at vw
    exact (mem_union.mp vw).resolve_right out
  have sub : B ⊆ A := fun _ k => side (q.rsub k) (Finset.disjoint_right.mp dis k)
  obtain ⟨_,_,two,_,ha,hc⟩ := boundary_count h q (cap _ q.hx) (cap _ q.hy)
  have high {v} (vw : v ∈ W) (hi : degIn J W v = 5) : v ∈ A := by
    apply side vw
    intro vt
    have := interior_low h cap v ⟨_,_,_,_,p,four,vt⟩
    omega
  have aa := high q.hx ha
  have ca := high q.hy hc
  have same (u) (ua : u ∈ A) (v) (vb : v ∈ B) : F.Adj u v ↔ J.Adj u v := by
    have lo := interior_low h cap v ⟨_,_,_,_,q,size,vb⟩
    obtain ⟨_,_,_,_,hx,hy⟩ := boundary_count h p (cap _ p.hx) (cap _ p.hy)
    exact ⟨fun e => ((j.edge_child _ ua _ (sub vb)).mp e).resolve_right (by
      rintro (⟨_,rfl⟩ | ⟨_,rfl⟩) <;> omega),fun e => (j.edge_child _ ua _ (sub vb)).mpr (.inl e)⟩
  have deg : degIn F B a = 2 := by
    have eq : anchors F B a = anchors J B a := by
      ext v
      simp only [mem_anchors]
      exact and_congr_right fun k => same a aa v k
    exact (congrArg Finset.card eq).trans two
  have left : M.Nonempty := by
    by_contra no
    have inc : anchors F A a ⊆ insert c (anchors F B a) := by
      intro v hv
      obtain ⟨va,av⟩ := mem_anchors.mp hv
      have k : v ∈ insert a (insert c B) := Classical.byContradiction
        fun out => no ⟨v,mem_sdiff.mpr ⟨va,out⟩⟩
      exact mem_insert.mpr (((mem_insert.mp k).resolve_left av.ne.symm |> mem_insert.mp).imp_right
        fun vb => mem_anchors.mpr ⟨vb,av⟩)
    have le := (crit.min_degree aa).trans ((card_le_card inc).trans (card_insert_le ..))
    unfold degIn at deg
    omega
  have pair : PairShores F A M B a c := by
    refine ⟨?_,by simp [M,q.x_not],by simp [M,q.y_not],q.ne,?_,left,q.right,?_⟩
    · ext v
      simp only [M,mem_insert,mem_union,mem_sdiff]
      grind
    · exact Finset.disjoint_left.mpr fun v k vb =>
        (mem_sdiff.mp k).2 (mem_insert_of_mem (mem_insert_of_mem vb))
    intro u um v vb e
    obtain ⟨ua,no⟩ := mem_sdiff.mp um
    have nu : u ∉ B := fun z => no (mem_insert_of_mem (mem_insert_of_mem z))
    have hit := q.boundary_vertex u (mem_sdiff.mpr ⟨p.subset ua,nu⟩) v vb ((same u ua v vb).mp e)
    exact no (mem_insert.mpr (hit.imp_right fun eq => mem_insert.mpr (.inl eq)))
  rcases pair.order crit with ok | rev
  · exact ⟨_,ok⟩
  have := (boundary_count crit rev (bound _ aa) (bound _ ca)).1
  omega

omit [Fintype V] in
theorem covered_after (cover : CoveredByFours J W U) :
    CoveredByFours (J ⊔ edge x y) (insert x (insert y L)) (U \ T) := by
  intro u hu
  obtain ⟨k,out⟩ := mem_sdiff.mp hu
  obtain ⟨a,c,R,B,q,size,bu,sub⟩ := cover u k
  have dis := detachable_apart h cap p q size bu out
  obtain ⟨M,keep⟩ := keep_four h cap p four q size dis
  exact ⟨_,_,M,B,keep,size,bu,fun _ hv => mem_sdiff.mpr ⟨sub hv,Finset.disjoint_right.mp dis hv⟩⟩
end

#print axioms covered_after
end ThreeEdges.Support.Policy
