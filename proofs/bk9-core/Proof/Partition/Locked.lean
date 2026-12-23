import Partition.Occupants

/-! # A353 v2 V §4 and VI §1. Two labels covering both their unions -/

namespace BK9.V3.Partition
open Finset

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {A K Q B R P : Finset V} {i j x w z : V}
  {F L : Book V} {p q : Position V}

/-- The labels have clique supports with only eight rows in their union.
This includes a marked pair of fives and a six paired with its five. -/
structure Locked (G : SimpleGraph V) (p : Position V) (i j : V) (A K : Finset V) : Prop where
  left : G.IsClique (A : Set V)
  right : G.IsClique (K : Set V)
  size : (A ∪ K).card = 8
  first : ∃ R z, p.left i = some (R,z) ∧ support G R = (A : Set V)
  second : ∃ P u, p.right j = some (P,u) ∧ support G P = (K : Set V)

omit [Fintype V] [DecidableRel G.Adj] in
theorem Locked.flip (l : Locked G p i j A K) : Locked G p.flip j i K A :=
  ⟨l.right,l.left,by rw [union_comm,l.size],l.second,l.first⟩

omit [DecidableEq V] [Fintype V] [DecidableRel G.Adj] in
theorem carry_clique (carry : Carries G F L i) (clique : G.IsClique (A : Set V))
    (old : ∃ R z, F i = some (R,z) ∧ support G R = (A : Set V)) :
    ∃ R z, L i = some (R,z) ∧ support G R = (A : Set V) := by
  obtain ⟨R,z,mem,eq⟩ := old
  obtain ⟨P,w,lab,sub⟩ := carry _ _ mem
  rw [eq] at sub
  have inside : P ⊆ A := (occupants P).trans sub
  exact ⟨P,w,lab,Set.Subset.antisymm sub (clique_support ⟨clique,rfl⟩ inside)⟩

omit [Fintype V] [DecidableRel G.Adj] in
theorem Locked.transport (l : Locked G p i j A K) (left : Carries G p.left q.left i)
    (right : Carries G p.right q.right j) : Locked G q i j A K :=
  ⟨l.left,l.right,l.size,carry_clique left l.left l.first,carry_clique right l.right l.second⟩

theorem Locked.cover (l : Locked G p i j A K) (h : Good G p)
    {u : V} (a : p.left i = some (R,z)) (b : p.right j = some (P,u)) :
    R ∪ P = A ∪ K := by
  obtain ⟨U,c,old,eq⟩ := l.first
  obtain ⟨T,d,lab,key⟩ := l.second
  rw [a] at old
  rw [b] at lab
  cases old
  cases lab
  have left := h.left.label _ _ _ a
  have right := h.right.label _ _ _ b
  have inc : R ⊆ A := (occupants R).trans eq.le
  have sub : P ⊆ K := (occupants P).trans key.le
  apply eq_of_subset_of_card_le (union_subset_union inc sub)
  rw [card_union_of_disjoint (h.primary.disj.mono left.sub right.sub),l.size,
    left.four.card_eq,right.four.card_eq]

theorem Locked.contact (l : Locked G p i j A K) (h : Good G p)
    (a : p.left i = some (R,z)) (hit : Completes G R w)
    {u : V} (b : p.right j = some (P,u)) : w ∈ P := by
  obtain ⟨U,c,old,eq⟩ := l.first
  rw [a] at old
  cases old
  have wa : w ∈ A := eq.le (show w ∈ support G R from Or.inr hit)
  have mem := mem_union_left K wa
  rw [← l.cover h a b] at mem
  exact (mem_union.mp mem).resolve_left hit.outside

theorem Locked.opposite (l : Locked G p i j A K) (m : Reverse.Minimum G)
    (h : Good G p) (high : High G p.B x) (xr : x ∈ R)
    (a : p.left i = some (R,z)) {u : V} (b : p.right j = some (P,u)) :
    P = anchors G p.H x := by
  have label := h.left.label _ _ _ a
  have other := h.right.label _ _ _ b
  have zp := l.contact h a label.record b
  exact h.primary.opp_coincide m.degree_le high.mem (high.saves m h.primary)
    other.sub other.four zp (label.record _ xr).symm

omit [Fintype V] [DecidableRel G.Adj] in
theorem Recorded.sole_of_five (a : Recorded G B Q z) (eq : support G Q = (A : Set V))
    (size : A.card = 5) : Sole G Q z := by
  have key : insert z Q = A := by
    have za : z ∈ A := eq.le (show z ∈ support G Q from Or.inr a.record)
    have inc : Q ⊆ A := (occupants Q).trans eq.le
    exact eq_of_subset_of_card_le (insert_subset za inc)
      (by rw [size,(a.four.insert a.record).card_eq])
  refine ⟨a.record,?_⟩
  intro u hit
  have ua : u ∈ A := eq.le (show u ∈ support G Q from Or.inr hit)
  rw [← key] at ua
  exact (mem_insert.mp ua).resolve_right hit.outside

theorem Locked.no_transfer (l : Locked G p i j A K) (m : Reverse.Minimum G)
    (h : Good G p) (size : K.card = 5) : ¬ Erased G p q i := by
  rintro ⟨x,w,s,R,k,L,c,d,sr,reg,eq⟩
  obtain ⟨z,lab⟩ := c.labelled
  obtain ⟨P,u,old,union⟩ := l.second
  have key := l.opposite m h c.high c.xr lab old
  have sole := (h.right.label _ _ _ old).sole_of_five union size
  rw [key] at sole
  exact d.diff ((sole.2 _ d.sp).trans (sole.2 _ d.xp).symm)

theorem Locked.next (l : Locked G p i j A K) (m : Reverse.Minimum G)
    (h : Good G p) (left : A.card = 5) (right : K.card = 5)
    (step : Move G p q) : Locked G q i j A K :=
  l.transport ((step.trace m h i).resolve_right (l.no_transfer m h right))
    ((step.flip.trace m h.flip j).resolve_right (l.flip.no_transfer m h.flip left))

theorem Locked.recurrent (l : Locked G p i j A K) (m : Reverse.Minimum G)
    (h : Ready G p) (walk : Relation.ReflTransGen (Move G) p q)
    (back : Relation.ReflTransGen (Move G) q p) : Locked G q i j A K :=
  l.transport (walk_carries m h walk back i)
    (walk_carries m h.flip (walk_flip walk) (walk_flip back) j)

end BK9.V3.Partition
