import Partition.PartialIndex

/-! # A353 v2 VIII §3. Recover an actual past use of the index
of a missing contact and transport the selective test -/

namespace BK9.V3.Partition
open Finset Relation

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {p : Position V} {D I : Finset V}
  {l k : Lift V} {x v : V}

theorem Stage.departed (g : Stage G p D l) (m : Reverse.Minimum G)
    (path : ReflTransGen (Transit G p D) l k) (old : x ∈ l.state.H) (now : x ∈ k.state.B) :
    ∃ n, ReflTransGen (Transit G p D) l n ∧ ∃ y r, Initiate G p D n.state x y r := by
  induction path with
  | refl => exact (disjoint_left.mp (g.tied.stable m).primary.disj now old).elim
  | @tail n t before step ih =>
    obtain ⟨u,y,a,_⟩ := step
    rw [(a.wide m).left] at now
    rcases mem_insert.mp (mem_erase.mp now).2 with e|mem
    · subst u
      exact ⟨n,before,y,_,a⟩
    exact ih mem

/-- Any such departure suffices. The changing index is uniquely
determined by the present row containing x. -/
theorem Stage.missing_use (g : Stage G p D l) (m : Reverse.Minimum G)
    (path : ReflTransGen (Transit G p D) l k) (old : x ∈ l.state.H)
    (c : Changing G p D k I) (row : x ∈ k.rows I) :
    ∃ n, ReflTransGen (Transit G p D) k n ∧ ∃ y r,
      Initiate G p D n.state x y r ∧ n.rows I = anchors G n.state.B x := by
  have t := g.reached m path
  have f := c.index m t
  obtain ⟨n,before,y,r,a⟩ := g.departed m path old (f.sub row)
  have walk := (g.terminal _ path).trans before
  obtain ⟨J,_,eq,change⟩ := a.index (l := n) m
  have cc := change.reached (g.reached m before) ((g.terminal _ before).trans path)
  have xj := a.departure_row m eq
  rw [← t.actualRows_eq walk J] at xj
  have same : I = J := by
    by_contra ne
    exact disjoint_left.mp (c.actual_apart m t (cc.index m t) ne) (actualRows_in .refl I row) xj
  exact ⟨n,walk,y,r,a,same.symm ▸ eq⟩

theorem Stage.sees_departure (g : Stage G p D l) (m : Reverse.Minimum G)
    (c : Changing G p D l I) (vh : v ∈ l.state.H) (no : ¬ Completes G (l.rows I) v)
    (path : ReflTransGen (Transit G p D) l k)
    (eq : k.rows I = anchors G k.state.B x) (edge : G.Adj v x) : v ∈ k.state.H := by
  apply ((g.reached m path).tied.filled v).resolve_left
  intro vb
  have here : v ∈ k.rows I := by rw [eq]; exact mem_anchors.mpr ⟨vb,edge.symm⟩
  exact no (((c.index m g).support m (actualRows_in path I here)).resolve_left fun h =>
    disjoint_right.mp (g.tied.stable m).primary.disj vh ((c.index m g).sub h))

theorem Stage.completion_back (g : Stage G p D l) (m : Reverse.Minimum G)
    (vh : v ∈ l.state.H) (path : ReflTransGen (Transit G p D) l k)
    (full : ∃ Q ⊆ k.state.B, G.IsNClique 4 Q ∧ Completes G Q v) :
    ∃ Q ⊆ l.state.B, G.IsNClique 4 Q ∧ Completes G Q v := by
  obtain ⟨Q,sub,four,comp⟩ := full
  obtain ⟨J,h⟩ := k.index Q
  subst Q
  have f : FourIndex G k J := ⟨sub,four⟩
  have old := (f.walk m (g.terminal _ path)).1
  have mem : v ∈ support G (l.rows J) := (old.walk m path).2 (.inr comp)
  exact ⟨_,old.sub,old.four,mem.resolve_left fun h =>
    disjoint_right.mp (g.tied.stable m).primary.disj vh (old.sub h)⟩

theorem Stage.no_selective (g : Stage G p D l) (m : Reverse.Minimum G)
    (c : Changing G p D l I) (unc : ¬ CountedFour G l.state.B (l.rows I))
    (vh : v ∈ l.state.H) (small : ¬ Large G v) (off : Off l.state.right v)
    (none : ¬ ∃ Q ⊆ l.state.B, G.IsNClique 4 Q ∧ Completes G Q v)
    (path : ReflTransGen (Transit G p D) l k)
    (eq : k.rows I = anchors G k.state.B x) (edge : G.Adj v x)
    {i z : V} {R : Finset V} (lab : k.state.right i = some (R,z)) :
    ¬ Selective G k.state x R := by
  have f := c.index m g
  have no : ¬ Completes G (l.rows I) v := fun h => none ⟨_,f.sub,f.four,h⟩
  have here := g.sees_departure m c vh no path eq edge
  have free := g.off_H m path vh off
  rintro (count|select)
  · rw [← eq] at count
    exact unc (count.walk m (g.terminal _ path))
  have full := ((select v (mem_anchors.mpr ⟨here,edge.symm⟩)
    (free _ _ _ lab)).resolve_left small).resolve_left (not_not.mpr free)
  exact none (g.completion_back m vh path full)

end BK9.V3.Partition
