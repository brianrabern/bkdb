import TripleGroups

/-! Connected groups of three assigned rows. See TRIANGLE_GROUPS.md. -/
namespace TripleGroups.Cluster
open TripleReturn TripleCascade
local notation "C" => Fin 3

/-- A terminal with two assigned rows at it, its own and
one from terminal 1. A free target needs all active places.
Terminal 0 must choose pair 2. -/
theorem two (c b d f : C) (own : c ≠ 0 ∧ b ≠ 0 ∧ c ≠ b)
    (inward : d ≠ 1 ∧ f ≠ 1 ∧ d ≠ f)
    (free : ∀ z : C, z ≠ 0 → z ≠ b → z ≠ f → c = z ∧ d = z) :
    c = 2 ∧ b = 1 ∧ ((d = 0 ∧ f = 2) ∨ (d = 2 ∧ f = 0)) := by
  have := free 1 (by decide)
  grind

/-- Terminal 0 receives both other rows and sends a 2 pair. -/
theorem three (d f e g : C) (one : d ≠ 1 ∧ f ≠ 1 ∧ d ≠ f)
    (two : e ≠ 2 ∧ g ≠ 2 ∧ e ≠ g)
    (cap : d = 0 → e ≠ 0) (covered : f = 2 ∨ g = 2) :
    d = 0 ∧ f = 2 ∧ e = 1 ∧ g = 0 := by
  revert d f e g
  decide

/-- A mark of each of 1 and 2, on pairs of colors 2 and 0.
If the selector contacts miss a port, change 0 in two turns.
Use selector color 1 at the possible 2 contact. -/
theorem self (s : C) (active : s ≠ 0) :
    View.good (flip 0 1) 1 s ∧ View.good (flip 1 (flip 0 1)) 1 (flip 1 s) ∧
    View.good (flip 0 2) 2 1 ∧ View.good (flip 1 (flip 0 2)) 2 (flip 1 1) ∧
    View.good (flip 0 0) 0 2 ∧ View.good (flip 1 (flip 0 0)) 0 2 ∧
    View.good (flip 1 (flip 0 0)) 1 2 := by
  revert s
  decide

/-- First turn 0 and 1 fixing 2, then just 0 fixing 0.
The third mixed row may enter 0 as well. -/
theorem chain :
    View.good (flip 2 2) 2 1 ∧ View.good (flip 0 (flip 2 2)) 2 1 ∧
    View.good (flip 2 0) (flip 2 0) 2 ∧ View.good (flip 0 (flip 2 0)) (flip 2 0) 2 ∧
    View.good (flip 2 1) 1 0 ∧ View.good (flip 0 (flip 2 1)) 1 0 ∧
    View.good (flip 0 (flip 2 0)) (flip 2 1) 2 := by decide

/-- First stage has at most two forbidden ports for color 2,
second stage has one for 0. -/
theorem ports (p q r : C) : ∃ (a b : C) (f : Bool),
    moved a f (flip b p) ≠ 2 ∧ moved a f (flip b q) ≠ 2 ∧ moved a f (flip b r) ≠ 0 := by
  revert p q r
  decide

/-- A row may meet both moving terminals. The second turn
cannot alter an original 0 at terminal 0 on a selector edge,
since the defect and the incoming pair use both 0 places. -/
theorem contact (left right : Bool) (c s : C)
    (used : left → c ≠ 0)
    (first : (left ∨ right) → c ≠ 2 → s ≠ 2)
    (second : left → c = 2 → s ≠ 0) :
    View.good (moved 2 left c) (moved 2 right c) s ∧
    View.good (moved 0 left (moved 2 left c)) (moved 2 right c) s := by
  revert left right c s
  decide

/-- For the parallel case, the leaf guard has 1 and 2 on
its common port. It cannot also contain a 0 there. -/
theorem third (p i j k : C) (split : i ≠ j ∧ i ≠ k ∧ j ≠ k)
    (full : p ≠ k) : ∃ a : C, a ≠ i ∧ a ≠ j ∧ a ≠ p := by
  exact ⟨k,split.2.1.symm,split.2.2.symm,full.symm⟩

/-- The center reads three pair colors. If these repeat,
up to renaming the singleton pattern is 1,0,1. -/
theorem star (a b c : C) (ea : a ≠ 0) (eb : b ≠ 1) (ec : c ≠ 2) :
    (a ≠ b ∧ a ≠ c ∧ b ≠ c) ∨
    (a = b ∧ a = 2) ∨ (a = c ∧ a = 1) ∨ (b = c ∧ b = 0) := by
  revert a b c
  decide

theorem crowded (touches : ℕ) (three : 4*3 + 3 ≤ touches) (cap : touches ≤ 3*2*2) :
    False := by omega

/-- Two agreeing 2 pairs, one 0 pair. Turn the center
fixing 2 and then terminal 2 fixing 1. -/
theorem star_turn :
    View.good (flip 2 2) 2 1 ∧ View.good (flip 2 2) 2 0 ∧
    View.good (flip 2 0) 0 1 ∧ View.good (flip 2 0) (flip 1 0) 1 ∧
    View.good 0 1 (flip 1 2) := by decide

/-- When the spare 0 at the center is shared with the leaf
on its common port, the guard turns with the leaf. -/
theorem shared : View.good (flip 2 0) 0 0 ∧
    View.good (flip 2 0) (flip 1 0) (flip 1 0) ∧
    View.good 2 (flip 1 2) (flip 1 0) := by decide

end TripleGroups.Cluster

namespace TripleGroups.Count

/-- For two marked terminals only one root remains. P counts
parents. If the star has four children then a two-mark repeated
outlet cannot be funded by that star's virtual marks. -/
theorem one_root (n j h l u w p : ℕ)
    (excess : n+u+l+w ≤ 4+j+h)
    (price : n+2*j+2*l+w ≤ 9)
    (sep : 4*j+2*h+2+l ≤ n+5)
    (heavy : h ≤ 2)
    (parents : p ≤ u+l) (child : 1 < n → 1 ≤ p)
    (star : p = 1 → n ≤ 5)
    (concentration : p = 1 → n = 5 → l = 0 → 1 ≤ w)
    (paired : p = 1 → n = 5 → l ≠ 1)
    (paid : p = 1 → n = 5 → 2*j+h ≤ 2) :
    n ≤ 5 ∧ (n = 5 → p = 2 ∧ h = 2 ∧ j = 1) := by
  omega

theorem two_parents (n j h l u w p : ℕ)
    (excess : n+u+l+w ≤ 4+j+h)
    (price : n+2*j+2*l+w ≤ 9)
    (sep : 4*j+2*h+2+l ≤ n+5)
    (heavy : h ≤ 2)
    (parents : p ≤ u+l) (child : 1 < n → 1 ≤ p)
    (star : p = 1 → n ≤ 5)
    (concentration : p = 1 → n = 5 → l = 0 → 1 ≤ w)
    (paired : p = 1 → n = 5 → l ≠ 1)
    (paid : p = 1 → n = 5 → 2*j+h ≤ 2)
    (sources : p = 2 → j = 1 → h ≠ 2) : n ≤ 4 := by
  obtain ⟨small,tight⟩ := one_root n j h l u w p excess price sep heavy parents child
    star concentration paired paid
  omega
end TripleGroups.Count

namespace TripleGroups.Cluster

/-- For an active two-edge conflict in a directed cycle, the
common port for the two singly occurring colors prevents sharing
any row, since the only candidate for sharing has that port
at one end but a different port at the other. -/
theorem cycle_ports (a b p : C) (blocked : a = b)
    (first : p = a) (second : p ≠ b) : False := second (first.trans blocked)

/-- For each triangle give the other agreeing end (3 denotes
the common nonterminal) and the color on the agreeing pair.
Test only the necessary singleton conditions. -/
abbrev Arc := Nat × Nat
def arcs (i : Nat) : List Arc :=
  ([0,1,2,3].filter (· != i)).flatMap fun v =>
    ([0,1,2].filter (· != i)).map fun c => (v,c)
def test (a b c : Arc) : Bool :=
  let t (i : Nat) := if i == 0 then a else if i == 1 then b else c
  let dest (i : Nat) := (t i).1
  let pair (i : Nat) := (t i).2
  let ns : List Nat := [0,1,2]
  let touched (i : Nat) := ns.filter fun j => j == i || dest j == i
  let feasible := ns.all fun i =>
    let g := touched i
    (g.map pair).count i ≤ 1 && ns.all fun z =>
      z == i || g.any (fun j => 3-j-pair j == z) || g.all (fun j => pair j == z)
  let isolated := ns.any fun i =>
    dest i == 3 && ns.all fun j => i == j || (dest j != 3 && dest j != i)
  let star := ns.all fun i => dest i == 3
  let cycle := ns.all fun i => dest i != 3 && dest (dest i) != i
  let step := ns.any fun y =>
    let x := dest y
    let z := 3-x-y
    x != 3 && (touched y).length == 1 && pair x == z &&
      ((touched x).length == 2 ||
       (dest z == x && pair y == x && pair z == y))
  !feasible || isolated || star || cycle || step

theorem orientation :
    (arcs 0).all (fun a => (arcs 1).all (fun b => (arcs 2).all (test a b))) = true := by
  decide +kernel

end TripleGroups.Cluster

#print axioms TripleGroups.Cluster.orientation
#print axioms TripleGroups.Cluster.ports
#print axioms TripleGroups.Cluster.contact
#print axioms TripleGroups.Cluster.chain
#print axioms TripleGroups.Cluster.star_turn
#print axioms TripleGroups.Count.two_parents
