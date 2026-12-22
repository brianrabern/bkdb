import Partition.Register

/-! # A353 v2 IV §4. Primary moves and registration of finite states -/

namespace BK9.V3.Partition

open Finset

structure Position (V : Type) where
  B : Finset V
  H : Finset V
  left : Book V
  right : Book V
  marks : Finset (V × V)

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {p q : Position V} {x y : V}

omit [DecidableEq V] in
noncomputable instance : Finite (Position V) := by
  classical
  let f (p : Position V) := (p.B, p.H, p.left, p.right, p.marks)
  apply Finite.of_injective f
  intro p q
  cases p
  cases q
  simp [f]

def Position.flip (p : Position V) : Position V :=
  ⟨p.H, p.B, p.right, p.left, p.marks.image Prod.swap⟩

/-- Local invariant, independent of automatic closure of the registrations. -/
structure Good (G : SimpleGraph V) [DecidableRel G.Adj] (p : Position V) : Prop where
  primary : Primary G p.B p.H
  small : ∀ x, Hole p.B p.H x → ¬ Large G x
  left : Well G p.B p.left
  right : Well G p.H p.right

structure Ready (G : SimpleGraph V) [DecidableRel G.Adj] (p : Position V) : Prop
    extends Good G p where
  left_complete : Complete G p.B p.H p.left
  right_complete : Complete G p.H p.B p.right

theorem Good.flip (g : Good G p) : Good G p.flip :=
  ⟨g.primary.flip, fun x h => g.small x h.flip, g.right, g.left⟩

theorem Ready.flip (g : Ready G p) : Ready G p.flip :=
  ⟨g.toGood.flip, g.right_complete, g.left_complete⟩

def Register (G : SimpleGraph V) [DecidableRel G.Adj] (p q : Position V) : Prop :=
  p.B = q.B ∧ p.H = q.H ∧ p.marks = q.marks ∧
    Extends G p.B p.H p.left q.left ∧ Extends G p.H p.B p.right q.right ∧
    Complete G p.B p.H q.left ∧ Complete G p.H p.B q.right

theorem Good.register (g : Good G p) (m : Reverse.Minimum G) : ∃ q, Register G p q := by
  obtain ⟨L, l, left⟩ := g.primary.register m g.left
  obtain ⟨R, r, right⟩ := g.primary.flip.register m g.right
  exact ⟨⟨p.B, p.H, L, R, p.marks⟩, rfl, rfl, rfl, l, r, left, right⟩

theorem Register.ready (reg : Register G p q) (g : Good G p) : Ready G q := by
  obtain ⟨lb, rh, _, l, r, lc, rc⟩ := reg
  constructor
  · constructor
    · rw [← lb, ← rh]; exact g.primary
    · rw [← lb, ← rh]; exact g.small
    · rw [← lb]; exact l.well
    · rw [← rh]; exact r.well
  · rw [← lb, ← rh]; exact lc
  · rw [← lb, ← rh]; exact rc

theorem first_ready (m : Reverse.Minimum G) :
    ∃ p, Ready G p ∧ p.marks = ∅ ∧ First G p.B p.H := by
  obtain ⟨B,H,first,small⟩ := initial m
  let a : Position V := ⟨B,H,fun _ => none,fun _ => none,∅⟩
  have blank (S : Finset V) : Well G S (fun _ => none) := by
    constructor <;> simp
  have good : Good G a := ⟨first.toPrimary, small, blank _, blank _⟩
  obtain ⟨p,r⟩ := good.register m
  refine ⟨p,r.ready good,r.2.2.1.symm,?_⟩
  rw [← r.1, ← r.2.1]
  exact first

/-- The four kinds of changes on a designated side from IV §4.
All possible choices are included. Other-side changes use `Position.flip`. -/
inductive Local (G : SimpleGraph V) [DecidableRel G.Adj] (p : Position V) :
    Position V → Prop where
  | fill (x : V) (hole : Hole p.B p.H x) (free : Free G (insert x p.B)) :
      Local G p { p with B := insert x p.B }
  | release (x y : V) (hole : Hole p.B p.H x) (old : y ∈ p.B)
      (no : ¬ Free G (insert x p.B)) (free : Free G ((insert x p.B).erase y))
      (same : cost G ((insert x p.B).erase y) = cost G p.B)
      (permission : ∀ Q ⊆ insert x p.B, G.IsNClique 5 Q → Permitted G Q y) :
      Local G p { p with B := (insert x p.B).erase y, left := revise p.left x y }
  | deletion (x : V) (old : x ∈ p.B) (small : ¬ Large G x)
      (off : ∀ i Q w, p.left i = some (Q,w) → x ∉ Q)
      (eq : cost G p.B = cost G (p.B.erase x) + 5) :
      Local G p { p with B := p.B.erase x }
  | large (x y : V) (old : x ∈ p.B) (large : Large G x)
      (eq : cost G p.B = cost G (p.B.erase x) + 5) (hy : y ∈ anchors G p.H x) :
      Local G p { p with B := insert y (p.B.erase x), H := (insert x p.H).erase y }

/-- Every local change preserves the primary objective and label invariant.
No restriction to initial ties is used. -/
theorem Local.good (step : Local G p q) (m : Reverse.Minimum G) (g : Good G p) :
    Good G q := by
  cases step with
  | fill x hole free =>
    have gain := (g.primary.feasible (m.degree_le _) hole free).2.1
    exact ⟨g.primary.fill hole free gain.le, fun z hz =>
      g.small z ⟨fun h => hz.1 (mem_insert_of_mem h), hz.2⟩,
      g.left.off (subset_insert _ _), g.right⟩
  | release x y hole old no free same perm =>
    refine ⟨(g.primary.release_compare hole (mem_insert_of_mem old) free).2 same.le, ?_,
      (g.primary.revise m g.left hole no free same perm).1, g.right⟩
    intro z hz
    by_cases ne : z = y
    · subst z
      obtain ⟨Q,sub,five,xq⟩ := activation g.primary.left no
      have yq : y ∈ Q := by
        by_contra miss
        exact free _ (fun _ hv => mem_erase.mpr ⟨fun e => miss (e ▸ hv), sub hv⟩) five
      exact fun large => g.small x hole (large.five m five yq xq)
    exact g.small z ⟨fun h => hz.1 (mem_erase.mpr ⟨ne, mem_insert_of_mem h⟩),hz.2⟩
  | deletion x old small off eq =>
    refine ⟨g.primary.omit_vertex old eq, ?_, g.left.erase off, g.right⟩
    intro z hz
    by_cases ne : z = x
    · exact ne.symm ▸ small
    exact g.small z ⟨fun h => hz.1 (mem_erase.mpr ⟨ne,h⟩), hz.2⟩
  | large x y old large eq hy =>
    obtain ⟨next, _, _, _, ly⟩ := g.primary.large_swap m old large eq hy
    have off : ∀ i Q w, p.left i = some (Q,w) → x ∉ Q :=
      fun i Q w hi hx => (g.left.label _ _ _ hi).nonlarge m hx large
    have off' : ∀ i Q w, p.right i = some (Q,w) → y ∉ Q :=
      fun i Q w hi h => (g.right.label _ _ _ hi).nonlarge m h ly
    refine ⟨next, ?_, (g.left.erase off).off (subset_insert _ _),
      (g.right.off (subset_insert _ _)).erase off'⟩
    intro z hz
    have zy : z ≠ y := fun e => hz.1 (mem_insert.mpr (Or.inl e))
    have zx : z ≠ x := fun e => hz.2 (mem_erase.mpr ⟨zy,mem_insert.mpr (Or.inl e)⟩)
    exact g.small z ⟨fun h => hz.1 (mem_insert_of_mem (mem_erase.mpr ⟨zx,h⟩)),
      fun h => hz.2 (mem_erase.mpr ⟨zy,mem_insert_of_mem h⟩)⟩

theorem Local.nonordinary (m : Reverse.Minimum G) (g : Good G p)
    (hole : Hole p.B p.H x) (old : y ∈ p.B)
    (no : ¬ Free G (insert x p.B)) (free : Free G ((insert x p.B).erase y))
    (same : cost G ((insert x p.B).erase y) = cost G p.B)
    (big : cost G (insert x p.B) = cost G p.B + 5) :
    Local G p { p with B := (insert x p.B).erase y, left := revise p.left x y } := by
  apply Local.release _ _ hole old no free same
  intro Q sub five
  have yq : y ∈ Q := by
    by_contra miss
    exact free _ (fun _ hv => mem_erase.mpr ⟨fun e => miss (e ▸ hv), sub hv⟩) five
  exact g.primary.permission m hole sub five big yq (fun e => hole.1 (e.symm ▸ old)) free

/-- Either orientation followed by all mandatory registrations. -/
def Preliminary (G : SimpleGraph V) [DecidableRel G.Adj] (p q : Position V) : Prop :=
  ∃ r, (Local G p r ∨ Local G p.flip r.flip) ∧ Register G r q

theorem Preliminary.ready (step : Preliminary G p q) (m : Reverse.Minimum G)
    (g : Ready G p) : Ready G q := by
  obtain ⟨r,move,reg⟩ := step
  apply reg.ready
  rcases move with left | right
  · exact left.good m g.toGood
  have h := right.good m g.flip.toGood
  exact ⟨h.primary.flip, fun x hx => h.small x hx.flip, h.right, h.left⟩

end BK9.V3.Partition
