import TripleGroups

/-! Selector identification and replay for the single-owner case. -/
namespace TripleReplayOwner
open TripleReturn TripleCascade TripleGroups
local notation "C" => Fin 3

/-- At a loose contact the auxiliary test treats its other
end as fixed. Two moving ends can also be used, provided their
new colors together with their old one use at most two colors. -/
theorem shared (x a b p : C)
    (left : View.good a x p) (right : View.good b x p) (pair : View.good a b x) :
    View.good a b p := by
  revert x a b p
  decide

theorem mono (x a b c : C) (ab : View.good a b x) (ac : View.good a c x)
    (bc : View.good b c x) : View.good a b c := by
  revert x a b c
  decide

/-- Pull a simultaneous exchange back to arbitrarily many
selectors. Each real selector uses its own numbering of ports. -/
theorem copy {L : Type} (port : L → C → C)
    (bij : ∀ l, Function.Bijective (port l)) (x y : C → C) (z : C)
    (perm : Function.Bijective x) (step : y = x ∨ y = flip z ∘ x) :
    ∀ l, Function.Bijective (x ∘ port l) ∧
      (y ∘ port l = x ∘ port l ∨ y ∘ port l = flip z ∘ (x ∘ port l)) := by
  intro l
  refine ⟨perm.comp (bij l),?_⟩
  rcases step with rfl|rfl
  · exact .inl rfl
  · exact .inr rfl

abbrev Move := Nat × Nat
abbrev Plan := Nat × Nat × Move × Move
structure Instance where
  root : Nat
  rows : List (Nat × Nat × Nat)
  stars : Nat
  loose : List Nat
  plans : List Plan

/-- Permutations in lexicographic order, stored low digit first. -/
def digits : List Nat := [21,15,19,7,11,5]
def atPort (i c : Nat) := (i / 3^c) % 3
def good (a b c : Nat) := a == b || b == c || c == a

/-- Positions are 3 * vertex + initial color (selector port
for the two selectors). root+3 represents any fixed outside vertex. -/
def init (n : Nat) (p : Plan) (i : Nat) :=
  if i / 3 == n+1 then atPort (digits[p.1]!) (i%3)
  else if i / 3 == n+2 then atPort (digits[p.2.1]!) (i%3)
  else i%3

def step (m : Move) (f : Nat → Nat) (i : Nat) :=
  let c := f i
  if ((m.2 >>> (i/3)) &&& 1) == 1 && c != m.1 then 3-m.1-c else c

def safe (s : Instance) (f : Nat → Nat) :=
  (s.rows.all fun r => good (f r.1) (f r.2.1) (f r.2.2)) &&
  s.loose.all fun i => s.loose.all fun j =>
    i%3 != j%3 || good (f i) (f j) (i%3)

/-- Three bits per occurrence. A set bit forbids the indicated
auxiliary port at either of the two intermediate colorings. -/
def forbidden (n : Nat) (f g : Nat → Nat) (perm : Nat) (i : Nat) :=
  let allowed (j : Nat) :=
    let u := 3*(n+2) + atPort perm j
    good (f i) (i%3) (f u) && good (g i) (i%3) (g u)
  (if allowed 0 then 0 else 1) + (if allowed 1 then 0 else 2) + (if allowed 2 then 0 else 4)

def masks (s : Instance) (p : Plan) : List Nat :=
  let m := p.2.2.1
  let k := p.2.2.2
  let f := step m (init s.root p)
  let g := step k f
  if p.1 < 6 && p.2.1 < 6 && m.1 < 3 && k.1 < 3 &&
     m.2 < 2^(s.root+3) && k.2 < 2^(s.root+3) &&
     safe s f && safe s g && good (g (3*s.root)) (g 1) (g 5) then
    digits.map fun r => s.loose.foldl (fun acc i => 8*acc + forbidden s.root f g r i) 0
  else []

def star (d : Nat) :=
  let v (p : Nat) := 2 ^ atPort d p
  512 * v 0 + 64 * v 0 + 8 * v 1 + v 2

def freePorts : Nat → List Nat → List Nat
  | 0, a => a
  | k+1, a => freePorts k (a.flatMap fun x => [8*x+1,8*x+2,8*x+4])

/-- A leaf has four loose occurrences on ports i,i,j,k.
Normalize the first triple by renaming. Without leaves, only
normalize the first loose port. -/
def vectors (s : Instance) :=
  let k := s.loose.length
  if s.stars == 2 then freePorts (k-8) (digits.map fun d => 4096*star 21 + star d)
  else if s.stars == 1 then freePorts (k-4) [star 21]
  else if k == 0 then [0] else freePorts (k-1) [1]

def check (s : Instance) :=
  let choices := s.plans.flatMap (masks s)
  s.stars ≤ 2 && 4*s.stars ≤ s.loose.length &&
    (vectors s).all fun v => choices.any fun m => (m &&& v) == 0

end TripleReplayOwner
#print axioms TripleReplayOwner.shared
#print axioms TripleReplayOwner.mono
#print axioms TripleReplayOwner.copy
