import TripleReplay

/-! Five uses on three ports. See docs/TRIANGLE_FIVE.md.
The colors are 0 (three links), 1 and 2 (one each). A star
means that all three ports touch the same vertex. -/
namespace TripleFive
open TripleGrowth TripleReplay Finset
open scoped Classical

variable {V L : Type} [Fintype L]

/-- Test only the exceptional background label. -/
theorem noStar {B : Board V L} {z : L}
    (other : ∀ l, l ∉ B.demands → l ≠ z → ∀ v, B.useAt l v ≤ 2)
    (miss : ∀ v, ∃ p, B.wt z p v = 0) : NoStar B := by
  intro l nd v
  by_cases e : l = z
  · subst l
    obtain ⟨p,h⟩ := miss v
    refine ⟨p,fun i w hw m => ?_⟩
    rw [mem_singleton.mp hw] at m
    unfold Board.wt at h
    cases i <;> omega
  by_contra c
  have h := B.three c
  simp only [Board.used,sum_singleton] at h
  have := other l nd e v
  omega

/-- Distinct ports (a,i), (b,j), (s). The three majority links
a,b,s contribute at most two incidences at any vertex. -/
structure Fork (V : Type) where
  a : V → Prop
  b : V → Prop
  s : V → Prop
  i : V → Prop
  j : V → Prop
  cap : ∀ w, s w → a w → b w → False
  ends : ∀ w u, s w → s u → w ≠ u → ∀ v, s v → v = w ∨ v = u

namespace Fork
variable (F : Fork V)

def LeftStar (w : V) := F.s w ∧ F.a w ∧ (F.b w ∨ F.j w)
def RightStar (u : V) := F.s u ∧ F.b u ∧ (F.a u ∨ F.i u)

/-- The common singleton joins the stars. On the left board
there are three lost incidences at w and at least two at u. -/
theorem pair {w u : V} (l : F.LeftStar w) (r : F.RightStar u) :
    w ≠ u ∧ (∀ v, F.s v ↔ v = w ∨ v = u) ∧
    (F.s w ∧ F.a w ∧ F.j w) ∧ (F.s u ∧ F.b u ∧ F.i u) := by
  have ne : w ≠ u := by
    rintro rfl
    exact F.cap w l.1 l.2.1 r.2.1
  exact ⟨ne,fun v => ⟨F.ends w u l.1 r.1 ne v,by
    rintro (rfl|rfl)
    · exact l.1
    · exact r.1⟩,⟨l.1,l.2.1,l.2.2.resolve_left (F.cap w l.1 l.2.1)⟩,
    ⟨r.1,r.2.1,r.2.2.resolve_left (fun a => F.cap u r.1 a r.2.1)⟩⟩

/-- Two path boards. An exceptional label can be tested using just
the three supports of its projected ports. -/
structure Test (B : Board V L) (X z : L) (star : V → Prop) : Prop where
  rules : Rules B X
  many : 4 ≤ B.demands.card
  dbl : Double B X
  others : ∀ l, l ∉ B.demands → l ≠ z → ∀ v, B.useAt l v ≤ 2
  support : ∀ v, (∀ p, 0 < B.wt z p v) → star v

theorem Test.forced {B : Board V L} {X z : L} {star : V → Prop}
    (h : Test B X z star) : ∃ v, star v := by
  by_contra! none
  refine TripleReplay.impossible h.rules h.many (noStar h.others ?_).short h.dbl
  intro v
  by_contra! all
  exact none v (h.support v (fun p => Nat.pos_of_ne_zero (all p)))

/-- If neither projection gives a cut, the common singleton is
exactly the edge between the two forced stars. -/
theorem forcedEdge {B D : Board V L} {X Y z : L}
    (left : Test B X z F.LeftStar) (right : Test D Y z F.RightStar) :
    ∃ w u, w ≠ u ∧ (∀ v, F.s v ↔ v = w ∨ v = u) ∧
      (F.s w ∧ F.a w ∧ F.j w) ∧ (F.s u ∧ F.b u ∧ F.i u) := by
  obtain ⟨w,h⟩ := left.forced
  obtain ⟨u,k⟩ := right.forced
  exact ⟨w,u,F.pair h k⟩

end Fork

/-- If the minority colors share a port, the star loses two
majority incidences and a minority incidence. Identify along the
surviving minority edge. Its far end loses that color too. -/
theorem shared (x y u v : ℕ) (a : x + 2 ≤ 2) (b : y + 1 ≤ 2)
    (c : u ≤ 2) (d : v + 1 ≤ 2) : x + u ≤ 2 ∧ y + v ≤ 2 := by omega

/-- At the contracted vertex of the distinct-port case a star uses
the whole residual degree, with exactly one incidence per port. -/
theorem residual (x y rest : ℕ) (counts : C → ℕ)
    (left : x + 3 ≤ 4) (right : y + 2 ≤ 4)
    (bound : rest + ∑ p, counts p ≤ x + y)
    (star : ∀ p, 1 ≤ counts p) :
    rest = 0 ∧ ∀ p, counts p = 1 := by
  have total : 3 ≤ ∑ p, counts p := by
    have h := sum_le_sum (s := univ) (fun p _ => star p)
    simpa [show Fintype.card C = 3 from rfl] using h
  refine ⟨by omega,fun p => ?_⟩
  have lo := sum_le_sum (s := univ.erase p) (fun i _ => star i)
  have n := card_erase_add_one (mem_univ p)
  rw [card_univ,show Fintype.card C = 3 from rfl] at n
  simp at lo
  have := add_sum_erase univ counts (mem_univ p)
  have := star p
  omega

/-- Lifting cuts on the edge lists. Each pair is an edge occurrence. -/
def Quiet (c : V → Bool) (E : List (V × V)) := ∀ e ∈ E, c e.1 = c e.2

theorem pull {W : Type} (π : V → W) (c : W → Bool) (E : List (V × V))
    (h : Quiet c (E.map (Prod.map π π))) : Quiet (c ∘ π) E := by
  intro e he
  exact h _ (List.mem_map_of_mem he)

theorem liftSingleton {W : Type} (π : V → W) (c : W → Bool)
    {w u : V} (same : π w = π u) : Quiet (c ∘ π) [(w,u)] := by
  simp [Quiet,same]

/-- Restore the isolated vertex beside the chosen neighbor.
The other chosen edges all avoid this vertex. -/
theorem restore {w u : V} (c : V → Bool)
    (E : List (V × V)) (miss : ∀ e ∈ E, e.1 ≠ w ∧ e.2 ≠ w)
    (h : Quiet c E) :
    ∃ d : V → Bool, (∀ v, v ≠ w → d v = c v) ∧ Quiet d ((w,u) :: E) := by
  let d := fun v => if v = w then c u else c v
  have off (v) (n : v ≠ w) : d v = c v := ite_eq_right n
  refine ⟨d,off,fun e he => ?_⟩
  rcases List.mem_cons.mp he with rfl | m
  · simp [d]
  rw [off _ (miss e m).1,off _ (miss e m).2]
  exact h e m

theorem boundary (rows terminals guards extras spare : ℕ)
    (cap : rows ≤ 107) (account : terminals + 6 * (guards + extras) + spare = rows)
    (t : 15 ≤ terminals) (s : terminals ≤ 18) (g : 12 ≤ guards) (e : 2 ≤ extras)
    (more : terminals < 18 → 14 ≤ guards) :
    terminals = 18 ∧ guards = 12 ∧ extras = 2 ∧ spare ≤ 5 := by omega

theorem order (rows stationary selectors : ℕ) (h : 108 ≤ rows)
    (pairs : rows ≤ 3 * stationary - 3) (slots : rows ≤ 6 * selectors) :
    37 ≤ stationary ∧ 18 ≤ selectors ∧ 55 ≤ stationary + selectors := by omega

#print axioms noStar
#print axioms Fork.forcedEdge
#print axioms shared
#print axioms residual
#print axioms pull
#print axioms liftSingleton
#print axioms restore
#print axioms boundary
#print axioms order
end TripleFive
