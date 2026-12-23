import Partition.TwinOmission

/-! # A353 v2 VI §3. Three options on an alleged opposite five -/

namespace BK9.V3.Partition
open Finset Relation

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {i x y : V} {p q : Position V} {Q R : Finset V}

theorem Ordinary.omissions_many (a : Ordinary G q i x R) (m : Reverse.Minimum G)
    (b : Best G p q) (sub : Q ⊆ insert x q.H) (five : G.IsNClique 5 Q) :
    x ∈ omissions G (insert x q.H) Q ∧ 3 ≤ (omissions G (insert x q.H) Q).card := by
  classical
  have g := b.stable m
  have h := g.primary.flip
  have xq := five_mem h.left sub five
  obtain ⟨y,hy,repair⟩ := a.other_release m b sub five
  have old : x ∈ omissions G (insert x q.H) Q := by
    rw [mem_omissions,erase_insert a.hole.2]
    exact ⟨xq,repair.big,h.left⟩
  refine ⟨old,?_⟩
  by_cases uniq : Unique G (insert x q.H) Q
  · have next : y ∈ omissions G (insert x q.H) Q :=
      mem_omissions.mpr ⟨(mem_erase.mp hy).2,repair.eq,repair.free⟩
    have lo := one_lt_card.mpr ⟨y,next,x,old,(mem_erase.mp hy).1⟩
    by_contra! small
    have key : omissions G (insert x q.H) Q = releases G (insert x q.H) Q := by
      ext v
      rw [mem_omissions,releases,mem_filter]
      exact ⟨fun hit => ⟨hit.1,hit.2.1⟩,fun hit => ⟨hit.1,hit.2,uniq.release hit.1⟩⟩
    have req : Request G q.H q.B (Q.erase x) x := by
      refine ⟨a.hole.flip,g.small _ a.hole,fun _ hv =>
        (mem_insert.mp (sub (mem_erase.mp hv).2)).resolve_left (mem_erase.mp hv).1,?_,.inr ?_⟩
      · rwa [insert_erase xq]
      rw [insert_erase xq,← key]
      omega
    obtain ⟨j,z,lab⟩ := g.right_complete _ _ req
    exact a.no_completion m b lab req.record.record
  have other : ∃ P ⊆ insert x q.H, G.IsNClique 5 P ∧ Q ≠ P := by
    by_contra! bad
    exact uniq ⟨sub,five,fun P ps pf => (bad _ ps pf).symm⟩
  obtain ⟨P,ps,pf,ne⟩ := other
  have four := (multiple_six h.left (h.hole_upper (m.degree_le _) a.hole.flip) sub ps five pf ne).1
  have inc : Q ∩ P ⊆ omissions G (insert x q.H) Q := by
    intro u hu
    obtain ⟨next,_,eq,_⟩ := h.multiple_exchange a.hole.flip m.degree_le sub ps five pf ne hu
    exact mem_omissions.mpr ⟨(mem_inter.mp hu).1,eq,next.left⟩
  exact le_trans (by rw [four]; decide) (card_le_card inc)

theorem Ordinary.omission_option (a : Ordinary G q i x R) (m : Reverse.Minimum G)
    (b : Best G p q) (sub : Q ⊆ insert x q.H) (five : G.IsNClique 5 Q)
    (mem : y ∈ omissions G (insert x q.H) Q) : OptionAt G p q y := by
  by_cases same : y = x
  · subst y
    exact ⟨q,.refl,i,R,a⟩
  have g := b.stable m
  obtain ⟨yq,eq,free⟩ := mem_omissions.mp mem
  obtain ⟨_,_,other⟩ := a.other_release m b sub five
  have own := (mem_insert.mp (sub yq)).resolve_left same
  have c : Repair G q.flip x y := ⟨a.hole.flip,own,other.no,other.big,free,eq⟩
  obtain ⟨r,step,left,right⟩ := a.repair m b c
  have hole : Hole r.B r.H y := by
    rw [left,right]
    exact ⟨disjoint_right.mp g.primary.disj own,notMem_erase _ _⟩
  rcases step.target.ordinary_side m hole with hit | ⟨j,T,ord⟩
  · exact ⟨r,.single step,hit⟩
  have small : cost G (insert y r.H) ≤ cost G r.H + 4 := ord.small
  rw [right,insert_erase (sub yq)] at small
  omega

end BK9.V3.Partition
