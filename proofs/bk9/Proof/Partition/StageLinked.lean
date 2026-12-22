import Partition.StageEdges

/-! # A353 v2 VII §3. Recurrence forces all entry contacts into one component -/

namespace BK9.V3.Partition
open Finset Relation

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {x y : V} {p r : Position V} {D T : Finset V}
  {l k : Lift V}

theorem Initiate.remove_closed (a : Initiate G p D l.state x y r) (m : Reverse.Minimum G)
    (sub : T ⊆ D) : (closedSets G (l.state.H \ T)).card =
      (closedSets G ((l.state.H \ T).erase x)).card := by
  obtain ⟨_,xh,_,deg,link,_⟩ := a.reduced m sub
  have eq := link.closed_eq (notMem_erase _ _) (by omega)
  rwa [insert_erase xh] at eq

theorem Stage.closed_eq (g : Stage G p D l) (m : Reverse.Minimum G) (sub : T ⊆ D)
    (walk : ReflTransGen (Transit G p D) l k) :
    (closedSets G (l.state.H \ T)).card = (closedSets G (k.state.H \ T)).card := by
  apply g.terminal.constant (fun s => OrderDual.toDual (closedSets G (s.state.H \ T)).card) _ walk
  intro s t path step
  obtain ⟨x,y,a,_⟩ := step
  change (closedSets G (t.state.H \ T)).card ≤ (closedSets G (s.state.H \ T)).card
  obtain ⟨next,_,yh,_⟩ := a.reduced m sub
  have five := (g.reached m path).entry_degree m a sub
  rw [next,a.remove_closed m sub]
  exact closed_le (fun h => yh (mem_sdiff.mp (mem_erase.mp h).2).1) (by omega)

theorem Stage.entry_linked (g : Stage G p D l) (m : Reverse.Minimum G)
    (a : Initiate G p D l.state x y r) (sub : T ⊆ D) :
    Linked G ((l.state.H \ T).erase x) y := by
  have eq : (closedSets G (l.state.H \ T)).card = (closedSets G (r.H \ T)).card :=
    g.closed_eq m sub (.single (a.advance (l := l)))
  obtain ⟨next,_,yh,_⟩ := a.reduced m sub
  rw [a.remove_closed m sub,next] at eq
  have deg := g.entry_degree m a sub
  exact linked_of_closed_eq (fun h => yh (mem_sdiff.mp (mem_erase.mp h).2).1)
    (by omega) eq.symm

theorem Stage.entry (g : Stage G p D l) (m : Reverse.Minimum G)
    (a : Initiate G p D l.state x y r) :
    (∀ v ∈ D, ¬ G.Adj y v) ∧
    degIn G ((l.state.H \ D).erase x) y = 5 ∧ Linked G ((l.state.H \ D).erase x) y ∧
    degIn G (l.state.H.erase x) y = 5 ∧ Linked G (l.state.H.erase x) y := by
  refine ⟨g.entry_misses m a,g.entry_degree m a (Subset.refl _),
    g.entry_linked m a (Subset.refl _),(a.wide m).effect m |>.contacts,?_⟩
  simpa using g.entry_linked m a (empty_subset D)

end BK9.V3.Partition
