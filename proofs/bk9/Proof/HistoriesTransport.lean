import HistoriesExchange

/-! A353 v2 VII §§2,4 and Z075 correction. A prefix can be extended
separately for each use. The transport proof only needs the present row. -/

namespace BK9.V3.Histories
open Finset BK9.V3.Partition

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q r s t : Position V} {W U : Step V} {l k : Trace V}
  {x a u : V} {D : Finset V}

theorem Walk.unchanged (h : Walk W q l r) (w : Wider G W) (m : Reverse.Minimum G)
    (hu : u ∈ q.B) (avoid : ¬ Touch l u) :
    u ∈ r.B ∧ degIn G r.B u = degIn G q.B u ∧ (Off r.left u ↔ Off q.left u) := by
  induction h with
  | nil => exact ⟨hu,rfl,Iff.rfl⟩
  | cons step _ ih =>
    simp only [touch_cons, not_or] at avoid
    obtain ⟨here,deg,lab⟩ := (w step).keeps m hu avoid.1.2
    obtain ⟨there,deg',lab'⟩ := ih here avoid.2
    exact ⟨there,deg'.trans deg,lab'.trans lab⟩

theorem Walk.touched (h : Walk W q l r) (w : Wider G W) (m : Reverse.Minimum G)
    (hu : u ∈ q.B) (used : Touch l u) : degIn G q.B u = 3 := by
  induction h with
  | nil => exact (touch_nil used).elim
  | @cons p q r x a l step _ ih =>
    have e := w step
    by_cases ua : u = a
    · exact ua.symm ▸ e.three m
    obtain ⟨here,deg,_⟩ := e.keeps m hu ua
    rw [← deg]
    apply ih here
    exact (touch_cons.mp used).resolve_left (fun h =>
      e.out ((h.resolve_right ua) ▸ hu))

theorem Walk.heavy (h : Walk W q l r) (w : Wider G W) (m : Reverse.Minimum G)
    (hu : u ∈ q.B) (high : 4 ≤ degIn G q.B u) :
    u ∈ r.B ∧ degIn G r.B u = degIn G q.B u ∧ (Off r.left u ↔ Off q.left u) :=
  h.unchanged w m hu fun hit => by have := h.touched w m hu hit; omega

theorem Walk.stationary (h : Walk (opposite U) q k s) (w : Wider G U)
    (hu : u ∈ q.B) (avoid : ¬ Touch k u) :
    u ∈ s.B ∧ (Off s.left u ↔ Off q.left u) := by
  induction h with
  | nil => exact ⟨hu,Iff.rfl⟩
  | @cons p q s x a l step _ ih =>
    have e := w (show U p.flip x a q.flip from step)
    have side : q.B = insert a (p.B.erase x) := e.send
    have book : q.left = revise p.left a x := e.right
    simp only [touch_cons,not_or] at avoid
    have here : u ∈ q.B := by rw [side]; exact mem_insert_of_mem (mem_erase.mpr ⟨avoid.1.1,hu⟩)
    obtain ⟨mem,lab⟩ := ih here avoid.2
    exact ⟨mem,lab.trans (by rw [book]; exact off_revise avoid.1.2 avoid.1.1)⟩

/-- At this use, the row is in the opposite four of some exchange. -/
def AtUse (G : SimpleGraph V) [DecidableRel G.Adj] (W : Step V)
    (q : Position V) (u : V) : Prop :=
  ∃ x a r, W q x a r ∧ u ∈ anchors G q.B x

/-- A walk exchanging a free row, or an extension to a use of a surviving
occupant. No quantification over the other node or the subsequent history. -/
def ReachUse (G : SimpleGraph V) [DecidableRel G.Adj] (W : Step V)
    (q : Position V) (u : V) : Prop :=
  ∃ l r, Walk W q l r ∧ (Touch l u ∨ AtUse G W r u)

def CanMove (W : Step V) (q : Position V) (u : V) : Prop :=
  ∃ l r, Walk W q l r ∧ Touch l u

omit [DecidableEq V] [DecidableRel G.Adj] [Fintype V] in
theorem canMove_of_step (h : Walk W q l r) (step : W r x u t) : CanMove W q u :=
  ⟨_,_,h.append (.single step), (x,u), by simp, .inr rfl⟩

theorem CanMove.transport (move : CanMove W q u) (m : Reverse.Minimum G)
    (w : Wider G W) (sq : Squares G W (opposite U)) (j : Walk (opposite U) q k s)
    (w' : Wider G U) (hu : u ∈ q.B) :
    u ∈ s.B ∧ (Off s.left u ↔ Off q.left u) ∧ degIn G s.B u = 3 := by
  obtain ⟨l,r,h,used⟩ := move
  obtain ⟨apart,z,trans,_⟩ := sq.rectangle h j
  obtain ⟨mem,lab⟩ := j.stationary w' hu (fun hit => (apart used hit).1 rfl)
  exact ⟨mem,lab,trans.touched w m mem used⟩

theorem AtUse.transport (use : AtUse G W q u) (m : Reverse.Minimum G)
    (w : Wider G W) (sq : Squares G W (opposite U)) (j : Walk (opposite U) q k s)
    (w' : Wider G U) :
    ¬ Touch k u ∧ degIn G s.B u ≤ 4 := by
  obtain ⟨x,a,r,h,hit⟩ := use
  obtain ⟨mem,adj⟩ := mem_anchors.mp hit
  obtain ⟨apart,z,trans,_⟩ := sq.strip h j
  have avoid : ¬ Touch k u := fun touch =>
    (apart (show Touch [(x,a)] x by simp) touch).2 adj
  exact ⟨avoid,(w trans).cap m (mem_anchors.mpr ⟨(j.stationary w' mem avoid).1,adj⟩)⟩

theorem ReachUse.transport (use : ReachUse G W q u) (m : Reverse.Minimum G)
    (w : Wider G W) (sq : Squares G W (opposite U)) (j : Walk (opposite U) q k s)
    (w' : Wider G U) (hu : u ∈ q.B) :
    u ∈ s.B ∧ (Off s.left u ↔ Off q.left u) ∧ degIn G s.B u ≤ 4 := by
  obtain ⟨l,r,h,e⟩ := use
  by_cases used : Touch l u
  · obtain ⟨mem,lab,deg⟩ := CanMove.transport ⟨l,r,h,used⟩ m w sq j w' hu
    exact ⟨mem,lab,by omega⟩
  obtain ⟨_,z,trans,other⟩ := sq.rectangle h j
  obtain ⟨avoid,cap⟩ := (e.resolve_left used).transport m w sq other w'
  obtain ⟨mem,lab⟩ := j.stationary w' hu avoid
  rw [(trans.unchanged w m mem used).2.1] at cap
  exact ⟨mem,lab,cap⟩

theorem ReachUse.cap (use : ReachUse G W q u) (m : Reverse.Minimum G)
    (w : Wider G W) (hu : u ∈ q.B) : degIn G q.B u ≤ 4 := by
  obtain ⟨l,r,h,why⟩ := use
  by_cases used : Touch l u
  · rw [h.touched w m hu used]; decide
  obtain ⟨x,a,s,step,hit⟩ := why.resolve_left used
  rw [← (h.unchanged w m hu used).2.1]
  exact (w step).cap m hit

end BK9.V3.Histories
