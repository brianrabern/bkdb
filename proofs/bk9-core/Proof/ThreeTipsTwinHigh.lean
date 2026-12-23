import ThreeTipsPersistence

/-! A353 v2 VIII §4. The shared-edge case is active but admits no
initiation. Any adjacent row saving five is the other, nonlarge completion. -/

namespace BK9.V3.Partition
open Finset Static Inactive Relation

variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj] {W D U Q R X : Finset V}
  {T : V → Finset V} {x y z u v a b i : V} {p q : Position V}


theorem WitnessGroups.twin_neighbour (s : WitnessGroups G J p q D W U T)
    (hx : x ∈ highs J W) (e : EdgeTwin G q x z) (own : y ∈ q.H)
    (save : cost G q.H = cost G (q.H.erase y) + 5) (adj : G.Adj x y) :
    anchors G q.B x = anchors G q.B y ∧ highGroup G q.B x = {x,y} ∧ ¬ Large G y := by
  have eq := s.twin_same hx ⟨z,e.hit,e.twins s.min⟩ own save adj
  have hit : Completes G (anchors G q.B x) y := by
    rw [eq]; exact fun _ h => (mem_anchors.mp h).2
  obtain ⟨i,R,u,lab,d,_⟩ := e
  have yu := (d.exact_right s.min hit).resolve_left adj.ne.symm
  subst u
  refine ⟨eq,?_,?_⟩
  · ext v
    simp only [highGroup,mem_completions,mem_insert,mem_singleton]
    exact ⟨fun hv => d.exact_right s.min hv,fun h => h.elim (fun h => h.symm ▸ d.xp)
      (fun h => h.symm ▸ hit)⟩
  exact fun big => (d.toPaired.flip s.min).small
    (big.five s.min (d.right.insert hit) (mem_insert_self _ _) (mem_insert_of_mem d.wp))


end BK9.V3.Partition
