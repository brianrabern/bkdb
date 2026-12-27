import TripleCluster

/-! At most one owner with three mixed rows and two marked terminals.
See docs/TRIANGLE_OWNERS.md. -/
namespace TripleOwners
open TripleReturn TripleCascade TripleGroups
local notation "C" => Fin 3

/-- Local coordinates: terminal and owner both read 1, the
stationary pair reads 2 with singleton 0. First turn both fixing
2. A further turn of the terminal fixing 1 is safe. -/
theorem second_turn (i : C) (other : i ≠ 2) :
    View.good (flip 2 1) (flip 2 1) 0 ∧
    View.good (flip 2 1) (flip 1 (flip 2 1)) 0 ∧
    View.good 2 (flip 1 2) 0 ∧
    View.good (flip 2 0) (flip 1 (flip 2 0)) 2 ∧
    View.good (flip 2 0) 0 i ∧
    View.good (flip 2 2) 2 i ∧
    View.good (flip 1 2) 2 0 := by
  revert i
  decide

/-- Either defect endpoint other than the marked terminal can
become the returning root. Its new color differs from its old one. -/
theorem finish (r r' t : C) (a : r ≠ 1) (b : t ≠ 1) (c : r ≠ t)
    (turn : r ≠ r') :
    View.good r' (flip 2 1) t ∨ View.good r' (flip 1 (flip 2 1)) t := by
  revert r r' t
  decide

namespace Census
open TripleGroups.Census
/-- Root sends one 1 and two 2s. Child sends two 0s and two 2s. -/
def fromR (e : Load) := e.1 + e.2.1
def fromP (e : Load) := e.2.2.1 + e.2.2.2
def count (e : Load) (z : Nat) :=
  if z == 0 then e.2.2.1 else if z == 1 then e.1 else e.2.1+e.2.2.2
def cap (e : Load) (cs : List Nat) :=
  colors.all fun z => count e z + cs.count z ≤ 2

def candidates := loads.filter fun e =>
  e.1 ≤ 1 && total e ≤ 4 && e.2.1 + e.2.2.2 ≤ 2 &&
    (total e != 4 || fromP e == 4)

/-- The sixth-edge colors are a (root) and b (child). -/
def blocked (a b z : Nat) (e : Load) :=
  (z == 0 && fromR e ≥ 2 && a != 0) ||
  (z == 1 && fromP e ≥ 2 && (b != 1 || fromP e == 4))

def terminal (a b t : Nat) (rs : List Row) : List Nat :=
  let cs := rs.map Prod.fst
  let single := colors.all fun z =>
    z == t || !free rs z || (rs.length == 2 && cs.all (· == z))
  if rs.length == 1 then [0] else if !single then [] else
    let forced := colors.any fun z => z != t && free rs z
    ((candidates.filter fun e => total e ≤ 2 && cap e (t :: cs) &&
      (!forced || total e == 0 || fromR e == 2 || fromP e == 2) &&
      (!free rs t || count e t == total e || blocked a b t e)).map code)

def outside (a b : Nat) (rs : List Row) : List Nat :=
  let cs := rs.map Prod.fst
  (candidates.filter fun e =>
    total e + rs.length ≤ 6 && cap e cs &&
    let virtual := a != 1 && (fromR e == 0 || rs.length ≥ 2) &&
      cap e (0 :: a :: cs)
    if rs.length == 1 && !virtual then
      let r := rs.headD (0,0)
      let k := 3-r.1-r.2
      count e k == total e && (total e != 2 ||
       (r.1 == 0 && fromR e == 2 && a == r.2) ||
       (r.1 == 1 && fromP e == 2 && b == r.2))
    else colors.all fun z => !free rs z || count e z == total e ||
      (z == 1 && virtual) ||
      (rs.length == 2 && total e == 1 && cs.all (· == z)) || blocked a b z e).map code

/-- Every other end is in one of the two terminal groups or in
a new group. Neither end of the third row is prescribed. -/
def shapes := [0,1,2,2].foldl
    (fun acc i => acc.flatMap (insertEnd i)) [[[0],[1]]]

def check (a b x y : Nat) (r : Row) (sh : Shape) :=
  let rs := fun g : List Nat => g.map fun i =>
    if i == 0 then (x,2-x) else if i == 1 then (y,1-y) else r
  let left := terminal a b 1 (rs (sh.headD []))
  let right := terminal a b 2 (rs (sh[1]!))
  let extra := if a == 0 then [0,4096] else [0]
  let rest := (sh.drop 2).map fun g => outside a b (rs g)
  let normal := left :: right :: extra :: rest
  let exceptional := sh.headD [] == [2,0] && sh[1]! == [1] && sh.length == 4 &&
    (sh.drop 2).contains [2,0] && (sh.drop 2).contains [1]
  if exceptional then
    !fit ((left.filter (· != 4352)) :: normal.drop 1) 8737 &&
    !fit (left :: right :: extra ::
      (sh.drop 2).map (fun g => (outside a b (rs g)).filter
        (fun n => g != [2,0] || n != 4353))) 8737
  else !fit normal 8737

def verify (a b : Nat) :=
  [0,2].all fun x => [0,1].all fun y => rows.all fun r => shapes.all (check a b x y r)
set_option maxHeartbeats 80000000 in
theorem all_loads : (colors.all fun a => colors.all (verify a)) = true := by
  decide +kernel
end Census
end TripleOwners
#print axioms TripleOwners.Census.all_loads

namespace TripleOwners
open TripleReturn TripleCascade
/-- Root has a child, and two real marks are at a
terminal (apart from its defect). Two root doubles there
cannot be accommodated if the root issues every mark. With
1 banned there must be a star on a free color. That star needs
the sixth edge so the original single would be there as well. -/
theorem crowded (terminal fixedColors doubles singles : ℕ)
    (r : terminal = 1) (m : fixedColors = 2) (d : doubles = 2)
    (q : 1 ≤ singles) (issued : singles ≠ 1)
    (slots : terminal + fixedColors + doubles + singles ≤ 6) : False := by omega

set_option maxHeartbeats 2000000 in
/-- The three or four owner ledger, with t real marks at
terminals, p parents, j owners paying twice, h heavy sites,
l lost charges, u nonpaying owners, w wasted marks, g doubles
hitting nonterminals. -/
theorem small (n t p j h l u w g : ℕ)
    (size : n ≤ 4) (tt : 2 ≤ t ∧ t ≤ 6)
    (par : 1 < n → 1 ≤ p) (cost : p ≤ u+l)
    (excess : n+u+l+w ≤ 4+j+h)
    (rep : 4*j+2*h+2+l ≤ n+5)
    (real : 2*h+t ≤ 6)
    (repeatCost : p = 1 ∨ n = 3 → 4*j + 2*h + t ≤ 6)
    (someReal : 2*j + 2*h + t ≤ 6)
    (singles : 4 ≤ t+w) (triples : t ≤ 4+w)
    (nonterm : 3*n+1 ≤ 4+g) (sparse : t ≤ 3 → 3*n+1 ≤ 2+g)
    (heavyOnly : 2*h+t = 6 → p = 1 → g ≤ 4*h+1)
    (few : p = 1 → t = 4 → h = 0 → g ≤ 5)
    (fewMore : p = 1 → t = 3 → h = 1 → g ≤ 7)
    (rootExit : n = 3 → p = 1 → h = 2 → False)
    (chain : n = 3 → p = 2 → h = 1 → t = 4 → False)
    (edges : p+1 ≤ n) : n ≤ 2 := by
  by_contra! high
  have : j ≤ 1 := by omega
  by_cases one : p = 1
  · specialize repeatCost (.inl one)
    specialize few one
    specialize fewMore one
    by_cases h3 : n = 3
    · have hh : h ≠ 2 := rootExit h3 one
      omega
    omega
  by_cases h3 : n = 3
  · have h2 : p = 2 := by omega
    specialize repeatCost (.inr h3)
    have hc : h = 1 → t ≠ 4 := chain h3 h2
    omega
  omega

/-- The unique two-owner profile puts a double from each
child port at both A and D. The sixth edge joins them.
When A and D turn fixing 0, the only active edges of the
child guard are on the doubled ports. The root guard has one
crossing 1 edge. -/
theorem finish_pair (p q c : Fin 3) (double : p ≠ 0) (clear : q ≠ 0) :
    View.good (flip 0 2) 2 p ∧ View.good (flip 0 1) 1 q ∧
    View.good (flip 0 c) (flip 0 c) 0 ∧ View.good 0 (flip 0 1) 2 := by
  revert p q c
  decide
end TripleOwners
#print axioms TripleOwners.small
#print axioms TripleOwners.second_turn
#print axioms TripleOwners.finish_pair
