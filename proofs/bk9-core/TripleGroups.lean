import TripleTwoRows

/-! Simultaneous turns and the two-root obstruction. See TRIANGLE_GROUPS.md. -/
namespace TripleGroups
open TripleReturn TripleCascade
local notation "C" => Fin 3

namespace Count
/-- r forest roots, n vertices. l internal edges that issue no mark.
At k=3 the available budget is 6+n-r. -/
theorem bound (n r j h l u w : ℕ)
    (excess : 3*n+r+w+u ≤ 6+n-r-l+n+j+h)
    (issued : r+l ≤ n)
    (price : n+j+2*j+h ≤ 6+n-r-l+u) :
    n+u+l+w+2*r ≤ 6+j+h ∧ n+2*j+2*l+w+3*r ≤ 12 := by
  omega

/-- A parent paying a mixed receipt has its sixth edge at
the receipt vertex. An issued mark there leaves room for at
most one real mark. The remaining stationary obstruction
cannot block both colors of an immediate root turn. -/
theorem mixed (realMarks other : ℕ)
    (obstruct : realMarks ≥ 2) (child : 1 ≤ other)
    (limit : realMarks+other ≤ 2) : False := by omega

theorem two_roots (n j h l u w : ℕ)
    (big : 3 ≤ n)
    (excess : n+u+l+w ≤ 2+j+h)
    (price : n+2*j+2*l+w ≤ 6)
    (separate : 4*j+2*h+1+l ≤ n+4)
    (heavy : h ≤ 2)
    (root : 1 ≤ u+l)
    (realCost : n = 3 → 4*j+2*h ≤ 5) :
    n = 3 ∧ h = 2 ∧ j = 0 ∧ w = 0 ∧ u+l = 1 := by
  omega
end Count

namespace Local
/-- Fix 2 at the terminal, then fix 1, changing the guard
with the terminal in the second step. The initial colors
of the ports for 2,1,1 are respectively 2,1,0. -/
theorem spare (s : C) (one : s ≠ 2) :
    View.good (flip 2 1) 1 s ∧
    View.good (flip 1 (flip 2 1)) 1 (flip 1 s) ∧
    View.good (flip 1 (flip 2 2)) 2 (flip 1 2) ∧
    View.good (flip 2 0) 0 1 ∧ View.good (flip 1 (flip 2 0)) 0 1 ∧
    flip 1 (flip 2 2) = 0 := by
  revert s
  decide
end Local

namespace Census
abbrev Row := Nat × Nat
abbrev Load := Nat × Nat × Nat × Nat
def colors : List Nat := [0,1,2]
def rows : List Row := [(0,1),(0,2),(1,0),(1,2),(2,0),(2,1)]
def digits : List Nat := [1,16,256,4096]
def loads : List Load := colors.flatMap fun a => colors.flatMap fun b =>
  colors.flatMap fun c => colors.map fun d => (a,b,c,d)
def total (e : Load) := e.1 + e.2.1 + e.2.2.1 + e.2.2.2
def code (e : Load) := e.1 + 16*e.2.1 + 256*e.2.2.1 + 4096*e.2.2.2
def atColor (e : Load) (z : Nat) :=
  if z == 0 then e.2.2.1 else if z == 1 then e.1 else e.2.1 + e.2.2.2
def fromRoot (e : Load) (z : Nat) :=
  if z == 0 then e.1 + e.2.1 else if z == 1 then e.2.2.1 + e.2.2.2 else 0
def free (rs : List Row) (z : Nat) := rs.all fun r => r.2 != z
def slots (rs : List Row) (e : Load) (t : Bool) :=
  colors.all fun z => atColor e z + (rs.map Prod.fst).count z +
    (if t && z == 2 then 1 else 0) ≤ 2

def allowed (rs : List Row) (e : Load) : Bool :=
  total e ≤ 6-rs.length && slots rs e false &&
  colors.all fun z => !free rs z || atColor e z == total e ||
    (fromRoot e z ≥ 2 && (total e != 4 || fromRoot e z == 4))

def ordinary (rs : List Row) : List Nat :=
  if let [r] := rs then
    let x := 3-r.1-r.2
    [0] ++ (if x == 0 then [256] else if x == 1 then [1] else [16,4096]) ++
    (if r.1 == 0 then [if x == 1 then 2 else 32] else
     if r.1 == 1 then [if x == 0 then 512 else 8192] else [])
  else [0] ++ digits ++ ((loads.filter fun e => total e ≥ 2 && allowed rs e).map code)

def terminal (rs : List Row) : List Nat :=
  if rs.length == 1 then [0]
  else if free rs 0 then
    if !free rs 2 && rs.length == 2 && rs.all (fun r => r.1 == 0) then [0,2,17] else [0]
  else (loads.filter fun e => total e ≤ 2 && slots rs e true &&
    (!free rs 2 || atColor e 2 == total e)).map code
end Census

namespace Census
/-- Indices 0,1,2 at the terminal and the other ends. -/
abbrev Shape := List (List Nat)
def shapes : List Shape := [
  [[0],[0],[1],[1],[2],[2]], [[0],[0],[1],[1,2],[2]], [[0],[0],[1,2],[1,2]],
  [[0],[0,1],[1],[2],[2]], [[0],[0,1],[1,2],[2]], [[0],[0,1,2],[1],[2]],
  [[0],[0,1,2],[1,2]],
  [[0,1],[0],[1],[2],[2]], [[0,1],[0],[1,2],[2]], [[0,1],[0,1],[2],[2]],
  [[0,1],[0,1,2],[2]], [[0,1],[0,2],[1],[2]], [[0,1],[0,2],[1,2]],
  [[0,1,2],[0],[1],[2]], [[0,1,2],[0],[1,2]], [[0,1,2],[0,1],[2]],
  [[0,1,2],[0,1,2]]]

/-- Each end can enter any old group except its mate's, or
start a new group. Group zero is the marked terminal. -/
def insertEnd (i : Nat) : Shape → List Shape
  | [] => [[[i]]]
  | g :: gs =>
    (if g.contains i then [] else [(i :: g) :: gs]) ++
    (insertEnd i gs).map (g :: ·)

def partitions := [1,1,2,2].foldl
    (fun acc i => acc.flatMap (insertEnd i)) [[[0],[0]]]

def key (swap : Bool) (sh : Shape) :=
  let value := fun i : Nat => if i == 0 then 1 else if (i == 1) == swap then 4 else 2
  let masks := sh.map (fun g => (g.map value).sum)
  (masks.headD 0, ((masks.drop 1).map fun i => (8 : Nat)^i).sum)

theorem coverage : partitions.all (fun sh =>
    shapes.any (fun s => key false sh == key false s || key true sh == key false s)) = true := by
  decide +kernel

def fit : List (List Nat) → Nat → Bool
  | [], goal => goal == 0
  | xs :: rest, goal => xs.any fun x => x ≤ goal && fit rest (goal-x)

/-- In the exceptional shape, two parallel rows connect the two
equal outlets. Require the root 1 doubles and one root 0 double
at each, represented by 1+256+4096. -/
def check (s t : Row) (sh : Shape) :=
  let rs := fun g : List Nat => g.map fun i => if i == 0 then (0,1) else if i == 1 then s else t
  let sets := (sh.drop 1).map fun g => ordinary (rs g)
  let all := terminal (rs (sh.headD [])) :: sets
  if sh == [[0],[0],[1,2],[1,2]] then
    !fit [all[0]!,all[1]!,all[2]!.filter (· != 4353),all[3]!] 8738
  else !fit all 8738

def rowCheck (s : Row) := rows.all fun t => shapes.all (check s t)
set_option maxHeartbeats 16000000 in
theorem census : rows.all rowCheck = true := by decide +kernel
end Census

/-- A simultaneous turn for a whole union of groups. In a
stationary row the singleton may also move. Only a cut at its
own color can separate a pair with a different color. -/
def moved (z : C) (t : Bool) (c : C) := if t then flip z c else c

theorem stationary (z c b : C) (u v w : Bool)
    (joined : b = z → c ≠ z → u = v) :
    View.good (moved z u c) (moved z v c) (moved z w b) := by
  revert z c b u v w
  decide

theorem group_turn {V L : Type} (z : C) (inside : V → Bool)
    (row : V → V → V → C → C → Prop) (edge : V → V → C → L → C → Prop)
    (closed : ∀ u v w c, row u v w c z → c ≠ z → inside u = inside v)
    (port : ∀ h, ∃ p, ∀ u v c, edge u v c h p → c ≠ z → inside u = inside v)
    (a b d : C) (i j k : V) (az : a ≠ z) (bz : b ≠ z) (ab : a ≠ b)
    (split : inside i ≠ inside j) :
    ∃ paint : L → C → C, (∀ h, Function.Bijective (paint h)) ∧
      (∀ u v w c e, row u v w c e →
        View.good (moved z (inside u) c) (moved z (inside v) c) (moved z (inside w) e)) ∧
      (∀ u v c h p, edge u v c h p →
        View.good (moved z (inside u) c) (moved z (inside v) c) (paint h p)) ∧
      View.good (moved z (inside i) a) (moved z (inside j) b) (moved z (inside k) d) := by
  choose p hp using port
  have ex (q r : C) : ∃ s : C, ∀ t, flip s t = r → t = q := by revert q r; decide
  choose s hs using ex
  refine ⟨fun h => flip (s (p h) z),fun h => (flip_spec _).1,?_,?_,?_⟩
  · intro u v w c e m
    apply stationary
    rintro rfl
    exact closed _ _ _ _ m
  · intro u v c h t m
    change View.good _ _ (moved z false (flip (s (p h) z) t))
    apply stationary
    intro eq
    exact hp h u v c (hs _ _ _ eq ▸ m)
  · have aux (x y f : Bool) (a b d z : C) (az : a ≠ z) (bz : b ≠ z) (ab : a ≠ b)
        (split : x ≠ y) :
        View.good (moved z x a) (moved z y b) (moved z f d) := by
      revert x y f a b d z
      decide
    exact aux _ _ _ _ _ _ _ az bz ab split

/-- In the surviving outlet shape, both 1-guard doubled ports
are internal. Only the original single and the other guard's
two 1 edges need attention. -/
theorem parallel_outlets (c b p : C) (double : p ≠ 0) :
    View.good (flip 0 c) (flip 0 c) b ∧
    View.good (flip 0 1) 1 (flip 1 0) ∧
    View.good 1 (flip 0 1) p ∧ View.good 0 (flip 0 1) 2 := by
  revert c b p
  decide

end TripleGroups
#print axioms TripleGroups.group_turn
#print axioms TripleGroups.Count.two_roots
#print axioms TripleGroups.Census.coverage
#print axioms TripleGroups.Census.census
#print axioms TripleGroups.parallel_outlets
