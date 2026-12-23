import Partition.TwoMissing
import HistoriesThree

/-! # A353 v2 VIII §3. Three new external contacts are impossible -/

namespace BK9.V3.Partition
open Finset Relation

variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj] {p : Position V} {D N W : Finset V}
  {l k : Lift V} {x y v : V}

theorem Joint.three_external (j : Joint G p D l k) (m : Reverse.Minimum G)
    (w : Witness G (k.state.H \ D) J W) (hv : v ∈ W)
    (three : N.card = 3) (ext : ∀ u ∈ N, Histories.External G p D l k v u)
    (limit : ∀ i R z, k.state.right i = some (R,z) → v ∈ R → (N ∩ R).card ≤ 1) : False := by
  obtain ⟨_,_,off,x,y,diff,a,b⟩ := Histories.three_missing m j w hv three ext limit
  have out : x ∉ N := fun hx => disjoint_left.mp (j.stage.tied.stable m).primary.disj
    a.now (ext x hx).now
  have many : 4 ≤ (insert x N).card := by rw [card_insert_of_notMem out,three]
  have small : ¬ Large G v := by
    apply j.stage.four_external m (mem_sdiff.mp (w.sub hv)).1 many
    intro u hu
    rcases mem_insert.mp hu with rfl|un
    · obtain ⟨I,c,row,no⟩ := a.node
      exact ⟨a.edge,I,c,actualRows_in .refl I row,no⟩
    exact ⟨(ext u un).edge,(ext u un).node⟩
  exact j.two_missing m w hv small off diff a.old b.old a.edge b.edge a.node b.node

end BK9.V3.Partition
