import Partition.Stable

/-! # A353 v2 VI §1. Both swaps at a six and the actual occupant set -/

namespace BK9.V3.Partition
open Finset Relation

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {R : Finset V} {i j x w s z u : V} {p q : Position V}

/-- Protected case 2, oriented from the label on the six. -/
structure CaseTwo (G : SimpleGraph V) [DecidableRel G.Adj] (p : Position V) (i x w s : V)
    (R : Finset V) : Prop where
  active : Protected G p i x R
  double : Double G (anchors G p.H x) R w x s

theorem CaseTwo.triangle (c : CaseTwo G p i x w s R) (m : Reverse.Minimum G)
    (h : Good G p) :
    Triangle G (insert x (anchors G p.H x)) (insert s (insert w R)) :=
  c.double.triangle m (c.active.opposite h c.double.sp)

theorem CaseTwo.locked (c : CaseTwo G p i x w s R) (m : Reverse.Minimum G)
    (h : Good G p) (lab : p.right j = some (anchors G p.H x,z)) :
    Locked G p i j (insert s (insert w R)) (insert x (anchors G p.H x)) := by
  have a := c.triangle m h
  obtain ⟨u,old⟩ := c.active.labelled
  have eq := card_union_add_card_inter (insert x (anchors G p.H x)) (insert s (insert w R))
  rw [a.three,a.five.card_eq,a.six.card_eq] at eq
  have supp := c.double.supports m
  exact ⟨a.six.isClique,a.five.isClique,by rw [union_comm]; omega,
    ⟨R,u,old,supp.2⟩,⟨_,z,lab,supp.1⟩⟩

theorem CaseTwo.moves (c : CaseTwo G p i x w s R) (m : Reverse.Minimum G)
    (h : Good G p) : Move G p (p.exchange x w) ∧ Move G p (p.exchange x s) := by
  have both := c.active.both_swaps m h c.double
  exact ⟨.inr (.inl (.inl both.1)),.inr (.inl (.inl both.2))⟩

theorem Protected.appears (c : Protected G p i x R)
    (hit : Completes G R w) (step : Move G p (p.exchange x w)) : w ∈ actual G p i := by
  obtain ⟨z,mem⟩ := c.labelled
  have lab : (p.exchange x w).left i = some ((insert w R).erase x,x) := by
    simp [Position.exchange,revise,mem,c.xr]
  exact actual_in (.single step) lab (mem_erase.mpr ⟨(hit _ c.xr).ne,mem_insert_self _ _⟩)

theorem CaseTwo.actual_eq (c : CaseTwo G p i x w s R) (m : Reverse.Minimum G)
    (g : Stable G p) : actual G p i = insert s (insert w R) := by
  obtain ⟨z,mem⟩ := c.active.labelled
  have sub := g.terminal.actual_support m g.toReady .refl mem
  rw [(c.double.supports m).2] at sub
  have both := c.moves m g.toGood
  exact Subset.antisymm sub (insert_subset (c.active.appears c.double.sp both.2)
    (insert_subset (c.active.appears c.double.xp both.1) (actual_in .refl mem)))

theorem Stable.no_actual (g : Stable G p) (m : Reverse.Minimum G)
    (walk : ReflTransGen (Move G) p q) (mem : u ∈ q.B) (off : Off q.left u)
    (j : V) : u ∉ actual G p j := by
  intro hit
  obtain ⟨r,up,Q,z,old,_⟩ := mem_actual.mp hit
  obtain ⟨P,w,lab,_⟩ := g.terminal.between m g.toReady up walk j _ _ old
  exact off j P w lab (g.terminal.actual_occupant m g.toReady walk lab hit mem)

theorem High.off_opposite (a : High G p.B x) (m : Reverse.Minimum G) (h : Good G p)
    (absent : ¬ ∃ j z, p.right j = some (anchors G p.H x,z))
    (mem : w ∈ anchors G p.H x) : Off p.right w := by
  intro j Q z lab wq
  have old := h.right.label _ _ _ lab
  have same := h.primary.opp_coincide m.degree_le a.mem (a.saves m h.primary)
    old.sub old.four wq (mem_anchors.mp mem).2
  exact absent ⟨j,z,same ▸ lab⟩

omit [Fintype V] [DecidableRel G.Adj] in
theorem Off.unchanged {F : Book V} (off : Off F w) (x : V) : revise F x w = F := by
  funext j
  cases mem : F j with
  | none => simp [revise,mem]
  | some data =>
    obtain ⟨Q,z⟩ := data
    simp [revise,mem,off j Q z mem]

theorem CaseTwo.no_opposite (c : CaseTwo G p i x w s R) (m : Reverse.Minimum G)
    (g : Stable G p) (absent : ¬ ∃ j z, p.right j = some (anchors G p.H x,z))
    (mem : u ∈ insert x (anchors G p.H x) ∩ insert s (insert w R)) (j : V) :
    u ∉ actual G p.flip j := by
  have off {v : V} (hv : v ∈ anchors G p.H x) := c.active.high.off_opposite m g.toGood absent hv
  rcases mem_insert.mp (mem_inter.mp mem).1 with rfl | up
  · have step := (c.moves m g.toGood).1
    apply g.flip.no_actual m (.single step.flip)
    · exact mem_erase.mpr ⟨(c.double.xp _ c.active.xr).ne.symm,mem_insert_self _ _⟩
    change Off (revise p.right _ w) _
    rw [(off c.double.xr).unchanged]
    exact fun _ _ _ lab hit => disjoint_left.mp g.primary.disj c.active.high.mem
      ((g.right.label _ _ _ lab).sub hit)
  exact g.flip.no_actual m .refl (mem_anchors.mp up).1 (off up) j

end BK9.V3.Partition
