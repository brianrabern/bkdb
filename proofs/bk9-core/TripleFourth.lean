import TripleIsolated

/-! Four occurrences on three ports. See docs/TRIANGLE_FOURTH.md.
The board carries edge marks. The local tests also record colors of
free slots, with false and true denoting the two surviving colors. -/

namespace TripleFourth
open TripleGrowth TripleIsolated Finset
open scoped Classical
variable {V L : Type} [Fintype L] {B : Board V L} {Z X Y : L}

/-- The enlarged cut at one of two middles and one of the two
singleton neighbors. Only the partner guard can still touch t. -/
structure Test (B : Board V L) (m t a : V) (s : Bool) where
  live : Finset L
  trial : Trial B live {m,t,a}
  distinct : m ≠ t ∧ m ≠ a ∧ t ≠ a
  guard : ∀ l ∈ live, l ∈ B.demands → B.Clear l {m,t,a}
  color : L → Bool
  slots : ∀ l ∈ live, l ∉ B.demands → B.useAt l t = 0 ∧
    B.useAt l m ≤ 1 ∧ B.useAt l a ≤ 2 ∧ (color l = s → B.useAt l a ≤ 1)

theorem Test.forced {m t a : V} {s : Bool} (T : Test B m t a s) (trap : B.Trapped) :
    ∃ l ∈ T.live, l ∉ B.demands ∧ T.color l ≠ s ∧
      B.useAt l m = 1 ∧ B.useAt l a = 2 := by
  obtain ⟨l,k,b⟩ := T.trial.block trap
  have g : l ∉ B.demands := fun h => b (T.guard l k h)
  obtain ⟨x,y,z,r⟩ := T.slots l k g
  obtain ⟨mt,ma,ta⟩ := T.distinct
  have h := B.three b
  rw [Board.used,sum_insert (by simp [mt,ma]),sum_pair ta] at h
  exact ⟨l,k,g,fun e => by have := r e; omega,by omega,by omega⟩

/-- For each middle, the same residual slot is used in both trials.
The two singletons take a slot each at their far ends. -/
structure Pair (B : Board V L) where
  mid : Bool → V
  t : V
  leaf : Bool → V
  hue : Bool → Bool
  spare : Bool → Bool
  test : ∀ i j, Test B (mid i) t (leaf j) (hue j)
  residual : ∀ i j l, l ∈ (test i j).live → l ∉ B.demands →
    0 < B.useAt l (mid i) → (test i j).color l = spare i

private theorem binary {a b c : Bool} (h : a ≠ b) (k : a ≠ c) : b = c := by
  cases a <;> cases b <;> cases c <;> simp_all

namespace Pair
variable (A : Pair B)

theorem opposite (trap : B.Trapped) (i j : Bool) : A.spare i ≠ A.hue j := by
  obtain ⟨l,k,g,d,h,_⟩ := (A.test i j).forced trap
  rwa [← A.residual i j l k g (by omega)]

theorem same (trap : B.Trapped) : A.hue false = A.hue true := by
  have h := A.opposite trap false false
  have k := A.opposite trap false true
  exact binary h k

/-- A bonus pair uses both colors at each middle, leaving just
one of each for the double port and the next blocker. -/
theorem noBonus (trap : B.Trapped) (double : Bool → Bool)
    (slots : ∀ i, double i ≠ A.spare i)
    (mixed : ¬ (A.hue false = A.hue true ∧ ∀ i, double i = A.hue false)) : False := by
  refine mixed ⟨A.same trap,fun i => ?_⟩
  have h := A.opposite trap i false
  have k := slots i
  exact binary (Ne.symm k) h

/-- Any further client needs both leaves. At either leaf its
incidences must fit alongside the singleton(s) and the new blocker. -/
theorem noThird (trap : B.Trapped) (m u : V)
    (hit : ∀ j, A.leaf j = m ∨ A.leaf j = u)
    (capacity : ∀ j l, l ∈ (A.test false j).live → l ∉ B.demands →
      B.useAt l (A.leaf j) + 1 + (if A.leaf false = A.leaf true then 1 else 0) +
        (if A.leaf j = m then 2 else 1) ≤ 4) : False := by
  have small (j) : A.leaf false ≠ A.leaf true ∧ A.leaf j ≠ m := by
    obtain ⟨l,k,g,_,_,e⟩ := (A.test false j).forced trap
    have := capacity j l k g
    split_ifs at this <;> simp_all
  exact (small false).1 (((hit false).resolve_left (small false).2).trans
    ((hit true).resolve_left (small true).2).symm)
end Pair

#print axioms Test.forced
#print axioms Pair.noBonus
#print axioms Pair.noThird

/-- Assign each client to the end of one fixed singleton on its path.
A collision must be a pair at a shared tip. -/
theorem two (trap : B.Trapped) (M : Finset V) (pick : V → Bool)
    (collision : ∀ m ∈ M, ∀ n ∈ M, m ≠ n → pick m = pick n →
      ∃ A : Pair B, ∀ q ∈ M, q ≠ m → q ≠ n →
        ∃ u, (∀ j, A.leaf j = q ∨ A.leaf j = u) ∧
          ∀ j l, l ∈ (A.test false j).live → l ∉ B.demands →
            B.useAt l (A.leaf j) + 1 + (if A.leaf false = A.leaf true then 1 else 0) +
              (if A.leaf j = q then 2 else 1) ≤ 4) : M.card ≤ 2 := by
  by_cases inj : Set.InjOn pick M
  · rw [← card_image_of_injOn inj]
    exact (card_le_univ _).trans (by simp)
  unfold Set.InjOn at inj
  push Not at inj
  obtain ⟨m,hm,n,hn,e,ne⟩ := inj
  obtain ⟨A,h⟩ := collision m hm n hn ne e
  have sub : M ⊆ {m,n} := by
    intro q hq
    simp only [mem_insert,mem_singleton]
    by_contra! outside
    obtain ⟨u,f,c⟩ := h q hq outside.1 outside.2
    exact A.noThird trap q u f c
  exact (card_le_card sub).trans (by simp [ne])

/-- The last step of the untouched-label argument. At an end e
of an edge to the next client, p e is the port of the new blocker.
Ports occurring once must continue as paths, whereas the repeated
one must be disjoint. Traversing the edge from the other endpoint
of the same client makes the two requirements incompatible. -/
theorem reverseEdge (p : V → C) (other next : V → V) (connected : C → Prop)
    (e : V)
    (forward : ∀ i, p i ≠ p (other i) ∧ p i ≠ p (next i) ∧ p (other i) ≠ p (next i))
    (back : ∀ i, p (next i) ≠ p (other (next i)) ∧ p i ≠ p (other (next i)))
    (once : ∀ i, connected (p i))
    (twice : ∀ i, p (other i) = p (other (next i)) → ¬ connected (p (other i))) :
    False := by
  obtain ⟨a,b,c⟩ := forward e
  obtain ⟨d,f⟩ := back e
  apply twice e _ (once (other e))
  unfold C at *
  omega

/-- Each of two missing ports must allow a trial obstructed by
a star, but a unique star can have only one incident outside port. -/
theorem oneStar (inc : C → ℕ) (p q : C) (d : p ≠ q)
    (cap : (∑ i, inc i) ≤ 1) (left : 0 < inc p) (right : 0 < inc q) : False := by
  have h := sum_le_sum_of_subset (f := inc) (subset_univ ({p,q} : Finset C))
  rw [sum_pair d] at h
  omega

#print axioms two
#print axioms reverseEdge
#print axioms oneStar

/-- Ends on clients of either full label are unavailable for
the direct or reserved charges. At a shared tip the two full
labels and their respective paths would already use four slots. -/
structure Loss (B : Board V L) (Z : L) (budget total : ℕ) where
  sites : Finset V
  touched : Bool → Finset V
  sub : ∀ i, touched i ⊆ sites
  capacity : ∀ v ∈ sites, v ∈ touched false → v ∈ touched true →
    B.useAt Z v + 2 + 2 ≤ 4
  ends : B.used Z sites ≤ total
  free : budget ≤ B.used Z (sites \ (touched false ∪ touched true))

namespace Loss
variable {budget total : ℕ} (A : Loss B Z budget total)

theorem bound : budget + B.used Z (A.touched false) + B.used Z (A.touched true) ≤ total := by
  have z : B.used Z (A.touched false ∩ A.touched true) = 0 := by
    apply sum_eq_zero
    intro v m
    obtain ⟨f,t⟩ := mem_inter.mp m
    have := A.capacity v (A.sub false f) f t
    omega
  have h : B.used Z (A.touched false ∪ A.touched true) +
      B.used Z (A.touched false ∩ A.touched true) =
      B.used Z (A.touched false) + B.used Z (A.touched true) := sum_union_inter
  have g := sum_sdiff (f := B.useAt Z) (union_subset (A.sub false) (A.sub true))
  have := A.free
  have := A.ends
  unfold Board.used at *
  omega

/-- At three charges a full label needs no help from Z.
At four it has to touch Z. -/
theorem price (left right : ℕ) (a : left ≤ 4) (b : right ≤ 4)
    (u : B.used Z (A.touched false) = 0 → left ≤ 3)
    (v : B.used Z (A.touched true) = 0 → right ≤ 3) :
    budget + left + right ≤ total + 6 := by
  have := A.bound
  omega
end Loss

/-- When a port joins q and t through u, all room left after
taking both paths consists of one slot at t and two at u.
This exhausts the port's three vertices. -/
theorem relay (trap : B.Trapped) (K : Finset L) (t u : V)
    (S : Finset V) (trial : Trial B K S)
    (full : ∀ l ∈ K, B.used l S = B.useAt l t + B.useAt l u)
    (guard : ∀ l ∈ K, l ∈ B.demands → B.Clear l S)
    (cap : ∀ l ∈ K, B.useAt l t ≤ 1 ∧ B.useAt l u ≤ 2) :
    ∃ l ∈ K, l ∉ B.demands ∧ B.useAt l t = 1 ∧ B.useAt l u = 2 := by
  obtain ⟨l,k,d⟩ := trial.block trap
  have h := B.three d
  rw [full l k] at h
  obtain ⟨_,_⟩ := cap l k
  exact ⟨l,k,fun m => d (guard l k m),by omega,by omega⟩

/-- In the disjoint trial add one of the two middles. When the
far end has just one contact, the chosen middle needs both other
ports, so it cannot be on the edge left outside. -/
theorem disjointRelay (trap : B.Trapped) (K : Finset L) (S : Finset V)
    (trial : Trial B K S) (u r : V) (j : ℕ)
    (full : ∀ l ∈ K, B.used l S = B.useAt l u + B.useAt l r)
    (cap : ∀ l ∈ K, B.useAt l u + j ≤ 2 ∧ B.useAt l r ≤ 2 ∧
      (j < 2 → B.useAt l r = 0)) : False := by
  obtain ⟨l,k,b⟩ := trial.block trap
  have h := B.three b
  rw [full l k] at h
  obtain ⟨_,_,_⟩ := cap l k
  omega

/-- The good boards cost twelve plus at most one for the
surviving monochromatic projection. The bad board must pay 11. -/
theorem need {G : Type} (A : Receipts G) (good bonuses paths paid : ℕ)
    (all : 3 * A.guards.card ≤ A.ordinary + good + paths)
    (pairs : A.both ≤ bonuses + paid) (bound : good + bonuses ≤ 13) :
    11 ≤ paths + paid + A.extra := by
  have := A.count
  have := A.many
  omega

/-- The three spare charges require seven ends. Two fourth
charges leave only six. The star-tip alternative spends three
ends before the other direct clients and reservations are counted. -/
theorem balance (left right clients extra tip budget : ℕ)
    (a : left ≤ 4) (b : right ≤ 4) (c : clients ≤ 2)
    (cost : 2 * clients + 3 * extra ≤ budget)
    (cases : (tip = 0 ∧ (budget + left + right ≤ 14 ∨ (clients ≤ 1 ∧ budget + left + right ≤ 15))) ∨
      (tip = 1 ∧ clients ≤ 1 ∧ budget ≤ 5 ∧ budget + left + right ≤ 11)) :
    left + right + clients + extra + tip ≤ 10 := by
  omega

#print axioms Loss.price
#print axioms relay
#print axioms need
#print axioms balance

#print axioms disjointRelay

/-- A double edge continuing outside can defeat one choice of
exit. Two disjoint exits cannot both lead to the same star. -/
theorem exits (a b w : V) (ab : a ≠ b) (continues : Prop)
    (left : continues ∨ a = w) (right : continues ∨ b = w) : continues := by
  by_contra h
  exact ab ((left.resolve_left h).trans (right.resolve_left h).symm)
#print axioms exits

/-- Combine the marked board with the two projections. Loss records
only ends away from a tip star, which already spends three. -/
theorem exclude {G : Type} (A : Receipts G) (trap : B.Trapped) (single : OneSingle B Z)
    (U : Full B X Z) (W : Full B Y Z)
    {budget total : ℕ} (D : Short B Z budget) (T : Loss B Z budget total)
    (good bonuses tip : ℕ) (g : good + bonuses ≤ 13)
    (paths : 3 * A.guards.card ≤ A.ordinary + good + (U.paths + W.paths + D.mid.card + tip))
    (pairs : A.both ≤ bonuses + (U.bonuses + W.bonuses))
    (extra : A.extra ≤ D.extra) (small : D.mid.card ≤ 2)
    (normal : B.used Z (T.touched false) = 0 → U.paths + U.bonuses ≤ 3)
    (cases : (tip = 0 ∧ total ≤ 8 ∧
      (D.mid.card ≤ 1 ∨ (B.used Z (T.touched true) = 0 → W.paths + W.bonuses ≤ 3))) ∨
      (tip = 1 ∧ total ≤ 5 ∧ D.mid.card ≤ 1 ∧
        (B.used Z (T.touched true) = 0 → W.paths + W.bonuses ≤ 3))) : False := by
  have n := need A _ _ _ _ paths pairs g
  have a := U.load trap single
  have b := W.load trap single
  have r := T.bound
  have c := short D
  have h := balance (U.paths + U.bonuses) (W.paths + W.bonuses) _ _ tip _
    a b small c (by
      rcases cases with ⟨e,f,d|d⟩|⟨e,f,s,d⟩
      · exact Or.inl ⟨e,Or.inr ⟨d,by omega⟩⟩
      · have := T.price _ _ a b normal d
        exact Or.inl ⟨e,Or.inl (by omega)⟩
      · have := T.price _ _ a b normal d
        exact Or.inr ⟨e,s,by omega,by omega⟩)
  omega

/-- After suppressing a split or contracting a star there are
at most two affected guards, costing at most two extra units each. -/
theorem suppressed (n full short affected : ℕ)
    (many : 12 ≤ n) (mono : full ≤ 6 * 3) (proj : short ≤ 1)
    (damage : affected ≤ 2 * 2) (pay : 2 * n ≤ full + short + affected) : False := by
  omega

/-- At 112 rows the three full omissions force the monochromatic
palette. This stops at the input to the local board cases. -/
theorem rows (P : L → C → Prop) (F : Finset L)
    (red : TripleStars.Reduced P F V) (present : ∀ l ∈ F, ∃ z, P l z)
    (r terminals guards spare : ℕ)
    (account : terminals + 6 * (guards + F.card) + spare = r)
    (t : 15 ≤ terminals) (top : terminals ≤ 18) (g : 12 ≤ guards)
    (more : terminals < 18 → 14 ≤ guards)
    (low : r ≤ 112) :
    terminals = 18 ∧ guards = 12 ∧ F.card = 3 ∧ spare ≤ 4 ∧
      (∀ l ∈ F, (TripleStars.colors P l).card = 1) := by
  obtain ⟨lo,rigid⟩ := TripleStars.rigid P F red present
  exact ⟨by omega,by omega,by omega,by omega,rigid (by omega)⟩

theorem boundary (r stationary selectors : ℕ) (low : 113 ≤ r)
    (pairs : r ≤ 3 * stationary - 3) (slots : r ≤ 6 * selectors)
    (at58 : stationary + selectors = 58) :
    stationary = 39 ∧ selectors = 19 ∧ (r = 113 ∨ r = 114) := by omega

#print axioms exclude
#print axioms suppressed
#print axioms rows
#print axioms boundary
end TripleFourth
