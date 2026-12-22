import Partition.Recurrent

/-! # A353 v2 V §4. Actual occupant supports in a terminal class -/

namespace BK9.V3.Partition
open Finset Relation

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {A Q : Finset V} {i j x y z : V} {p q r : Position V}

/-- All vertices actually occupying a given left label somewhere in the
future of r. The opposite side uses the same definition at r.flip. -/
noncomputable def actual (G : SimpleGraph V) [DecidableRel G.Adj] (r : Position V) (i : V) :
    Finset V := by
  classical
  exact univ.filter fun x => ∃ p, ReflTransGen (Move G) r p ∧
    ∃ Q z, p.left i = some (Q,z) ∧ x ∈ Q

@[simp] theorem mem_actual :
    x ∈ actual G r i ↔ ∃ p, ReflTransGen (Move G) r p ∧
      ∃ Q z, p.left i = some (Q,z) ∧ x ∈ Q := by
  classical
  simp [actual]

theorem Terminal.flip (t : Terminal (Move G) r) : Terminal (Move G) r.flip := by
  intro q path
  have old : ReflTransGen (Move G) r q.flip := by simpa using walk_flip path
  simpa using walk_flip (t q.flip old)

theorem Terminal.between (t : Terminal (Move G) r) (m : Reverse.Minimum G) (h : Ready G r)
    (up : ReflTransGen (Move G) r p) (uq : ReflTransGen (Move G) r q) :
    Fixed G p.left q.left := fixed_of_return m (walk_ready m up h)
      ((t _ up).trans uq) ((t _ uq).trans up)

theorem actual_in (up : ReflTransGen (Move G) r p) (mem : p.left i = some (Q,z)) :
    Q ⊆ actual G r i := fun _ hx => mem_actual.mpr ⟨p,up,Q,z,mem,hx⟩

theorem Terminal.actual_support (t : Terminal (Move G) r) (m : Reverse.Minimum G)
    (h : Ready G r) (up : ReflTransGen (Move G) r p) (mem : p.left i = some (Q,z)) :
    (↑(actual G r i) : Set V) ⊆ support G Q := by
  intro x hx
  obtain ⟨q,uq,R,w,lab,xr⟩ := mem_actual.mp hx
  obtain ⟨A,u,other,eq⟩ := t.between m h up uq i Q z mem
  rw [lab] at other
  cases other
  rw [← eq]
  exact Or.inl xr

theorem Terminal.actual_clique (t : Terminal (Move G) r) (m : Reverse.Minimum G)
    (h : Ready G r) (i : V) : G.IsClique (↑(actual G r i) : Set V) := by
  intro x hx y hy diff
  obtain ⟨p,up,Q,z,mem,xq⟩ := mem_actual.mp hx
  rcases t.actual_support m h up mem hy with yq | cy
  · exact ((walk_ready m up h).left.label _ _ _ mem).four.isClique xq yq diff
  exact (cy _ xq).symm

theorem actual_small (m : Reverse.Minimum G) (h : Ready G r)
    (mem : x ∈ actual G r i) : ¬ Large G x := by
  obtain ⟨p,up,Q,z,lab,xq⟩ := mem_actual.mp mem
  exact ((walk_ready m up h).left.label _ _ _ lab).nonlarge m xq

theorem Terminal.actual_bound (t : Terminal (Move G) r) (m : Reverse.Minimum G)
    (h : Ready G r) (i : V) : (actual G r i).card ≤ 6 := by
  by_contra! bad
  obtain ⟨A,sub,size⟩ := exists_subset_card_eq (show 7 ≤ (actual G r i).card from bad)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by omega)
  have seven : G.IsNClique 7 A := ⟨fun _ u _ v ne => t.actual_clique m h i (sub u) (sub v) ne,size⟩
  exact actual_small m h (sub hx) ⟨A,seven,hx⟩

theorem Terminal.actual_occupant (t : Terminal (Move G) r) (m : Reverse.Minimum G)
    (h : Ready G r) (up : ReflTransGen (Move G) r p) (mem : p.left i = some (Q,z))
    (hx : x ∈ actual G r i) (own : x ∈ p.B) : x ∈ Q := by
  have g := walk_ready m up h
  have label := g.left.label _ _ _ mem
  exact (t.actual_support m h up mem hx).resolve_right
    fun hit => g.primary.left _ (insert_subset own label.sub) (label.four.insert hit)

theorem Terminal.actual_apart (t : Terminal (Move G) r) (m : Reverse.Minimum G)
    (h : Ready G r) (diff : i ≠ j) : Disjoint (actual G r i) (actual G r j) := by
  apply disjoint_left.mpr
  intro x hi hj
  obtain ⟨p,up,Q,z,lab,xq⟩ := mem_actual.mp hi
  obtain ⟨q,uq,R,w,mem,_⟩ := mem_actual.mp hj
  obtain ⟨A,u,other,_⟩ := t.between m h uq up j R w mem
  have well := (walk_ready m up h).left
  have own := (well.label _ _ _ lab).sub xq
  exact disjoint_left.mp (well.apart _ _ _ _ _ _ lab other diff) xq
    (t.actual_occupant m h up other hj own)

end BK9.V3.Partition
