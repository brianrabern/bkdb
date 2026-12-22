import Partition.BondRows

/-! # A353 v2 VII §3. A representative at an ordinary index is off-label and an option -/

namespace BK9.V3.Partition
open Finset Relation

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {p : Position V} {D I : Finset V} {l k : Lift V} {x y : V}

theorem departure_on_path (m : Reverse.Minimum G) (walk : ReflTransGen (Transit G p D) l k)
    (start : y ∉ l.state.B) (last : y ∈ k.state.B) :
    ∃ n, ReflTransGen (Transit G p D) l n ∧ ∃ z r, Initiate G p D n.state y z r := by
  induction walk with
  | refl => exact (start last).elim
  | @tail n k up step ih =>
    obtain ⟨u,v,a,_⟩ := step
    rw [(a.wide m).left] at last
    rcases mem_insert.mp (mem_erase.mp last).2 with same | old
    · subst u
      exact ⟨n,up,v,k.state,a⟩
    exact ih old

theorem Stage.representative (g : Stage G p D l) (m : Reverse.Minimum G)
    (f : FourIndex G l I) (eq : l.rows I = anchors G l.state.B x)
    (off : Off l.state.right x) (walk : ReflTransGen (Transit G p D) l k)
    (mem : y ∈ actualRows G p D l I) (own : y ∈ k.state.H) :
    y ∉ D ∧ Off k.state.right y ∧ (¬ Large G y → OptionAt G p k.state y) := by
  have t := g.reached m walk
  have start := disjoint_right.mp (t.tied.stable m).primary.disj own
  have later : y ∈ actualRows G p D k I := (g.actualRows_eq walk I) ▸ mem
  obtain ⟨j,path,hit⟩ := mem_actualRows.mp later
  have last := (((f.walk m walk).1.walk m path).1).sub hit
  obtain ⟨n,up,z,r,a⟩ := departure_on_path m path start last
  have w := a.wide m
  have e := w.effect m
  have next := walk.trans up
  have atN := (f.walk m next).1
  have present : y ∈ actualRows G p D n I := (g.actualRows_eq next I) ▸ mem
  have full := (atN.support m present).resolve_left fun h =>
    disjoint_right.mp (a.source.stable m).primary.disj e.own (atN.sub h)
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (n.rows I).card by rw [atN.four.card_eq]; decide)
  have key := w.four_eq m atN.sub atN.four
    (not_disjoint_iff.mpr ⟨u,hu,mem_anchors.mpr ⟨atN.sub hu,full _ hu⟩⟩)
  have free := g.free_use m eq off next w key
  refine ⟨a.out,(t.reached m up).off_H m (t.terminal _ up) e.own free,?_⟩
  intro small
  have d : Departure G n.state y := ⟨e.own,small,free,e.saves⟩
  exact (d.option m a.source.toBest).before (transit_restricted m up)

end BK9.V3.Partition
