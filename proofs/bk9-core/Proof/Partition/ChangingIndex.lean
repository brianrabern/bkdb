import Partition.ActualRows

/-! # A353 v2 VII §3. Changing indices never overlap any other indexed four -/

namespace BK9.V3.Partition
open Finset Relation

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {p q r : Position V} {D I J Q : Finset V} {l k n : Lift V} {x y : V}

/-- At some reachable state an actual initiation uses this four. -/
def Changing (G : SimpleGraph V) [DecidableRel G.Adj] (p : Position V) (D : Finset V)
    (l : Lift V) (I : Finset V) : Prop :=
  ∃ k, ReflTransGen (Transit G p D) l k ∧ ∃ x y r,
    Initiate G p D k.state x y r ∧ k.rows I = anchors G k.state.B x

theorem Initiate.index (a : Initiate G p D l.state x y r) (m : Reverse.Minimum G) :
    ∃ I, FourIndex G l I ∧ l.rows I = anchors G l.state.B x ∧ Changing G p D l I := by
  obtain ⟨I,eq⟩ := l.index (anchors G l.state.B x)
  refine ⟨I,⟨by rw [eq]; exact filter_subset _ _,by rw [eq]; exact (a.wide m).four m⟩,
    eq,l,.refl,x,y,r,a,eq⟩

theorem Changing.index (a : Changing G p D l I) (m : Reverse.Minimum G) (g : Stage G p D l) :
    FourIndex G l I := by
  obtain ⟨k,walk,x,y,r,act,eq⟩ := a
  have atK : FourIndex G k I :=
    ⟨by rw [eq]; exact filter_subset _ _,by rw [eq]; exact (act.wide m).four m⟩
  exact (atK.walk m (g.terminal _ walk)).1

theorem Changing.reached (a : Changing G p D l I) (g : Stage G p D l)
    (path : ReflTransGen (Transit G p D) l k) : Changing G p D k I := by
  obtain ⟨n,walk,data⟩ := a
  exact ⟨n,(g.terminal _ path).trans walk,data⟩

theorem Changing.separate (a : Changing G p D l I) (m : Reverse.Minimum G)
    (f : FourIndex G l J) (ne : I ≠ J) : Disjoint (l.rows I) (l.rows J) := by
  obtain ⟨k,walk,x,y,r,step,eq⟩ := a
  have atK := (f.walk m walk).1
  rw [l.disjoint k]
  by_contra meet
  rw [eq] at meet
  exact ne (k.rows_inj (eq.trans ((step.wide m).four_eq m atK.sub atK.four
    (fun h => meet h.symm)).symm))

theorem Changing.nonoverlap (a : Changing G p D l I) (m : Reverse.Minimum G)
    (sub : Q ⊆ l.state.B) (four : G.IsNClique 4 Q) (meet : ¬ Disjoint (l.rows I) Q) :
    l.rows I = Q := by
  obtain ⟨J,h⟩ := l.index Q
  subst Q
  have eq : I = J := by
    by_contra diff
    exact meet (a.separate m ⟨sub,four⟩ diff)
  rw [eq]

theorem Changing.actual_apart (a : Changing G p D l I) (m : Reverse.Minimum G)
    (g : Stage G p D l) (f : FourIndex G l J) (ne : I ≠ J) :
    Disjoint (actualRows G p D l I) (actualRows G p D l J) := by
  apply disjoint_left.mpr
  intro x xi xj
  obtain ⟨k,walk,h⟩ := mem_actualRows.mp xi
  have xb := (((a.index m g).walk m walk).1).sub h
  have hit : x ∈ k.rows J := by rw [g.index_rows m f walk]; exact mem_inter.mpr ⟨xj,xb⟩
  exact disjoint_left.mp ((l.disjoint k I J).mp (a.separate m f ne)) h hit

theorem Initiate.departure_row (a : Initiate G p D l.state x y r) (m : Reverse.Minimum G)
    (eq : l.rows I = anchors G l.state.B x) : x ∈ actualRows G p D l I := by
  have w := a.wide m
  have out := disjoint_right.mp (a.source.stable m).primary.disj (w.effect m).own
  apply actualRows_in (.single (a.advance (l := l))) I
  rw [Lift.rows_change (l := l) (x := x) (y := y) rfl,eq,
    image_swap_present (fun h => out (mem_anchors.mp h).1) (w.effect m).hit]
  exact mem_erase.mpr ⟨(mem_anchors.mp (w.effect m).hit).2.ne,mem_insert_self _ _⟩

end BK9.V3.Partition
