import Mathlib.Data.Fin.Basic

/-! Normalized local calculations for adjoining two high cliques.
A shared low forbids at most one unordered pair of distinct colors.
Pair codes 0 to 5 stand for 01,02,03,12,13,23. -/
namespace PairCover

structure Order where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

def perm (x : Order) :=
  [x.a,x.b,x.c,x.d].all (· < 4) &&
  x.a != x.b && x.a != x.c && x.a != x.d && x.b != x.c && x.b != x.d && x.c != x.d

def orders : List Order :=
  [⟨0,1,2,3⟩,
   ⟨0,1,3,2⟩,
   ⟨0,2,1,3⟩,
   ⟨0,2,3,1⟩,
   ⟨0,3,1,2⟩,
   ⟨0,3,2,1⟩,
   ⟨1,0,2,3⟩,
   ⟨1,0,3,2⟩,
   ⟨1,2,0,3⟩,
   ⟨1,2,3,0⟩,
   ⟨1,3,0,2⟩,
   ⟨1,3,2,0⟩,
   ⟨2,0,1,3⟩,
   ⟨2,0,3,1⟩,
   ⟨2,1,0,3⟩,
   ⟨2,1,3,0⟩,
   ⟨2,3,0,1⟩,
   ⟨2,3,1,0⟩,
   ⟨3,0,1,2⟩,
   ⟨3,0,2,1⟩,
   ⟨3,1,0,2⟩,
   ⟨3,1,2,0⟩,
   ⟨3,2,0,1⟩,
   ⟨3,2,1,0⟩]

theorem valid : orders.all perm = true := by decide +kernel

def bad (i x y : ℕ) : Bool :=
  let a := if i < 3 then 0 else if i < 5 then 1 else 2
  let b := if i < 3 then i+1 else if i < 5 then i-1 else 3
  (x == a && y == b) || (x == b && y == a)

def test (f : ℕ → Bool) := [0,1,2,3,4,5].all f

/-- Positions are identified along a matching. The other three
edges, in order of their left ends 1,2,3, have right ends
(2,3,1), (0,3,2) or (2,3,0). The left leaf forbids color zero.
The right leaf is at 0 in shape 0, and at 1 otherwise. -/
def aligned (shape ban i j k : ℕ) (x : Order) : Bool :=
  x.a != 0 && (if shape == 0 then x.a else x.b) != ban &&
  !(bad i x.b (if shape == 1 then x.a else x.c)) &&
  !(bad j x.c x.d) &&
  !(bad k x.d (if shape == 0 then x.b else if shape == 1 then x.c else x.a))

def exceptional (shape ban i j k : ℕ) :=
  (shape == 0 && ban == 1 && i == 0 && j == 0 && k == 0) ||
  (shape == 1 && ban == 0 && j < 3 && k < 3)

set_option maxHeartbeats 12000000 in
theorem seven :
    [0,1,2].all (fun shape => [0,1].all (fun ban =>
      test fun i => test fun j => test fun k =>
        exceptional shape ban i j k || orders.any (aligned shape ban i j k))) = true := by
  decide +kernel

/-- Shape 0, after also trying the opposite matching on the
six-cycle. All its edges forbid 01. The isolated edge forbids h. -/
def first (h : ℕ) (x y : Order) :=
  perm x && perm y && x.a != 0 && y.a != 1 && !(bad h x.a y.a) &&
  !(bad 0 x.b y.b) && !(bad 0 x.c y.c) && !(bad 0 x.d y.d) &&
  !(bad 0 x.b y.c) && !(bad 0 x.c y.d) && !(bad 0 x.d y.b)

theorem first_escape :
    (test fun h => first h ⟨1,0,2,3⟩ ⟨2,0,3,1⟩ ||
      first h ⟨1,0,2,3⟩ ⟨3,0,2,1⟩) = true := by decide +kernel

/-- Shape 1. Put color 0 at both ends of the edge from 1 to 0.
The other two nonmatching edges forbid pairs containing zero. -/
def second (i j : ℕ) (x : Order) :=
  perm x && x.b == 0 && x.a != 0 &&
  !(bad i x.a x.b) && !(bad j x.b x.a) &&
  [0,1,2].all fun k => !(bad k x.c x.d) && !(bad k x.d x.c)

theorem second_escape :
    (test fun i => test fun j => orders.any (second i j)) = true := by decide +kernel

/-- In the six-row case with three double edges, suppose the free
ends have disjoint permissible lists, normalized to {0,1}, {2,3}.
Choose their two colors to escape the two prohibitions at the
double edge whose colors will be interchanged. -/
theorem six :
    (test fun i => test fun j =>
      [0,1].any fun a => [2,3].any fun b => !(bad i a b) && !(bad j a b)) = true := by
  decide +kernel

/-- With two double edges and two single edges one needs distinct
representatives from two lists of at least two colors each. -/
def member (i a : ℕ) := [0,1,2,3].any fun b => bad i a b

theorem singles :
    (test fun i => test fun j => orders.any fun x =>
      member i x.a && member j x.b) = true := by decide +kernel

theorem eight_budget : 4*4 < (24 : ℕ) := by decide

#print axioms singles
#print axioms valid
#print axioms seven
#print axioms first_escape
#print axioms second_escape
#print axioms six
end PairCover
