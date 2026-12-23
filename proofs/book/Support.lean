import HoldSets
import Partition.Exit

/-!
# Holding vertices across a partition

Releasability is equality in the actual cost bound. A bare edge lies
in no five-clique. Its ends, when held apart, are both unreleasable.
A hold only needs some such neighbour. Several holds can use the same
neighbour.

The local test for a release is a count on a set of indices. It allows
a split support. Only full partitions need to be compared.
-/

namespace ThreeEdges
open Finset SimpleGraph BK9 BK9.V3.Partition

variable {V I : Type} [Fintype V] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj]

namespace Holds

/-- How many prescriptions of the given sign belong to these indices? -/
def load (index : V → I) (H : Holds V) (D : Finset I) (b : Bool) :=
  H.filter fun p => p.2 = b ∧ index p.1 ∈ D

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem total (index : V → I) (H : Holds V) (D : Finset I) :
    ∑ i ∈ D, net index H i =
      ((load index H D true).card : ℤ) - (load index H D false).card := by
  rw [load,load,card_filter,card_filter]
  push_cast
  simp only [net]
  rw [sum_comm,← sum_sub_distrib]
  apply sum_congr rfl
  rintro ⟨v,b⟩ _
  cases b <;> simp [unit,sum_neg_distrib]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem balance_on {index : V → I} {H : Holds V} (h : Balanced index H)
    (D : Finset I) (b : Bool) :
    (load index H D (!b)).card ≤ (load index H D b).card + D.card := by
  have up := sum_le_sum (s := D) (fun i _ => (h i).2)
  have lo := sum_le_sum (s := D) (fun i _ => (h i).1)
  rw [total,sum_const] at up lo
  simp only [nsmul_eq_mul,mul_one,mul_neg] at up lo
  cases b <;> simp only [Bool.not_false,Bool.not_true] <;> omega

end Holds

abbrev Sides (V : Type) := Bool → Finset V

namespace Support

def Bare (G : SimpleGraph V) (x y : V) :=
  G.Adj x y ∧ ∀ F, G.IsNClique 5 F → x ∈ F → y ∉ F

def Release (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) (x : V) :=
  x ∈ X ∧ cost G X = cost G (X.erase x) + 5

def Respects (s : Sides V) (H : Holds V) :=
  ∀ v b, (v,b) ∈ H → v ∈ s b

def Protected (G : SimpleGraph V) (H : Holds V) :=
  ∀ x b, (x,b) ∈ H → ∃ y, (y,!b) ∈ H ∧ Bare G x y

variable {s : Sides V} {x y : V} {b : Bool} {H : Holds V} {index : V → I}
    {X Y : Finset V}

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem Bare.symm (e : Bare G x y) : Bare G y x :=
  ⟨e.1.symm,fun F h hy hx => e.2 F h hx hy⟩

/-- A bare neighbour of a releasable vertex cannot be opposite it. -/
theorem same_side (degree : ∀ v, G.degree v ≤ 9) (h : Primary G X Y)
    (rel : Release G X x) (e : Bare G x y) : y ∉ Y := by
  intro hy
  have q := (h.opposite (degree x) rel.1 rel.2).2.1
  have five := q.insert (fun _ hv => (mem_anchors.mp hv).2)
  exact e.2 _ five (mem_insert_self ..) (mem_insert_of_mem (mem_anchors.mpr ⟨hy,e.1⟩))

/-- Any four-clique meeting a release support on the other side equals it. -/
theorem rigid (degree : ∀ v, G.degree v ≤ 9) (h : Primary G X Y)
    (rel : Release G X x) {P : Finset V} (sub : P ⊆ Y) (four : G.IsNClique 4 P)
    (meet : ¬ Disjoint P (anchors G Y x)) : P = anchors G Y x := by
  have hole : Hole Y (X.erase x) x :=
    ⟨Finset.disjoint_left.mp h.disj rel.1,notMem_erase _ _⟩
  have next := (h.omit_vertex rel.1 rel.2).flip
  have q := (h.opposite (degree x) rel.1 rel.2).2.1
  obtain ⟨K,u,small⟩ := next.four_ordinary hole (degree x) q.card_eq
  have five := q.insert (fun _ hv => (mem_anchors.mp hv).2)
  have eq := u.only _ (insert_subset_insert x (show anchors G Y x ⊆ Y from filter_subset ..)) five
  have key : K.erase x = anchors G Y x := by rw [← eq,erase_insert (by simp)]
  rw [← key] at meet ⊢
  exact next.nonoverlap hole degree u (.inl small) sub four meet

/-- At a full primary state, distinct supports force a bare edge. -/
theorem bare_of_different (degree : ∀ v, G.degree v ≤ 9) (h : Primary G X Y)
    (fill : Filled X Y) (rx : Release G X x) (ry : Release G X y)
    (adj : G.Adj x y) (ne : anchors G Y x ≠ anchors G Y y) : Bare G x y := by
  refine ⟨adj,?_⟩
  intro F five hx hy
  obtain ⟨v,hv,out⟩ := not_subset.mp (fun sub => h.left F sub five)
  have vy := (fill v).resolve_left out
  have ax : v ∈ anchors G Y x := mem_anchors.mpr ⟨vy,
    five.isClique hx hv (fun e => out (e ▸ rx.1))⟩
  have ay : v ∈ anchors G Y y := mem_anchors.mpr ⟨vy,
    five.isClique hy hv (fun e => out (e ▸ ry.1))⟩
  exact ne (rigid degree h ry (filter_subset ..) (h.opposite (degree x) rx.1 rx.2).2.1
    (not_disjoint_iff.mpr ⟨v,ax,ay⟩))

/-- Replace x by w on b and w by x on the other side. -/
def exchange (s : Sides V) (b : Bool) (x w : V) : Sides V :=
  fun c => if c = b then insert w ((s b).erase x) else insert x ((s (!b)).erase w)

/-- A local test with no choice of partner. The indices in D cover
the possible holds in R, and x belongs to these indices. Count x
among the occupants on its current side. -/
def Room (index : V → I) (s : Sides V) (b : Bool)
    (x : V) (R : Finset V) (D : Finset I) :=
  index x ∈ D ∧ (∀ w ∈ R, index w ∈ D) ∧
    (s b |>.filter fun v => index v ∈ D).card + D.card ≤ R.card + 1

omit [Fintype V] in
/-- Count unheld replacements even while changing the prescriptions.
Only the prescriptions on the releasing side have to be in place. -/
theorem supply {R S : Finset V} {D : Finset I} (zone : ∀ v ∈ R, index v ∈ D)
    (sub : S ⊆ (s b).filter fun v => index v ∈ D)
    (onSide : ∀ v, (v,b) ∈ H → v ∈ s b ∧ v ∉ S)
    (bal : Holds.Balanced index H) :
    R.card + S.card ≤ (R.filter fun w => (w,!b) ∉ H).card +
      ((s b).filter fun v => index v ∈ D).card + D.card := by
  let P := (s b).filter fun v => index v ∈ D
  have right : (R.filter fun w => (w,!b) ∈ H).card ≤ (Holds.load index H D (!b)).card := by
    apply card_le_card_of_injOn (fun w => (w,!b))
    · intro w hw
      obtain ⟨m,h⟩ := mem_filter.mp hw
      exact mem_filter.mpr ⟨h,rfl,zone w m⟩
    · exact fun _ _ _ _ e => congrArg Prod.fst e
  have left : (Holds.load index H D b).card ≤ (P \ S).card := by
    apply card_le_card_of_injOn Prod.fst
    · rintro ⟨v,c⟩ hm
      obtain ⟨m,e,inside⟩ := mem_filter.mp hm
      change c = b at e
      subst c
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨(onSide _ m).1,inside⟩,(onSide _ m).2⟩
    · intro u hu v hv eq
      exact Prod.ext eq ((mem_filter.mp hu).2.1.trans (mem_filter.mp hv).2.1.symm)
  have count := Holds.balance_on bal D b
  have split := card_filter_add_card_filter_not (s := R) (fun w => (w,!b) ∈ H)
  have diff : (P \ S).card + S.card = P.card := card_sdiff_add_card_eq_card sub
  change _ ≤ _ + P.card + _
  omega

omit [Fintype V] in
/-- If every candidate were still held, the receiving side would
have at least |R|+1 holds. The releasing side has lost x. -/
theorem spare {R : Finset V} {D : Finset I} (space : Room index s b x R D)
    (m : x ∈ s b) (out : x ∉ R) (xnew : (x,!b) ∈ H)
    (onSide : ∀ v, (v,b) ∈ H → v ∈ s b ∧ v ≠ x)
    (bal : Holds.Balanced index H) : ∃ w ∈ R, (w,!b) ∉ H := by
  by_contra! full
  obtain ⟨xi,zone,cap⟩ := space
  have cover : ∀ w ∈ insert x R, index w ∈ D := by
    intro w hw
    rcases mem_insert.mp hw with rfl | hw
    · exact xi
    · exact zone w hw
  have sub : {x} ⊆ ((s b).filter fun v => index v ∈ D) := singleton_subset_iff.mpr (mem_filter.mpr ⟨m,xi⟩)
  have count := supply (s := s) (b := b) cover sub (by simpa using onSide) bal
  have empty : ((insert x R).filter fun w => (w,!b) ∉ H) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨m,no⟩ := mem_filter.mp hw
    rcases mem_insert.mp m with rfl | m
    · exact no xnew
    · exact no (full w m)
  rw [empty,card_empty,card_insert_of_notMem out,card_singleton] at count
  omega

#print axioms supply
end Support
end ThreeEdges
