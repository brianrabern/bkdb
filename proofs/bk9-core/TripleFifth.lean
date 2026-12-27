import TripleFourth
import TripleMixed

/-! One singleton and two double ports. See docs/TRIANGLE_FIFTH.md.
We work after the local path and projection reductions. -/
namespace TripleFifth
open TripleGrowth TripleIsolated Finset
open scoped Classical
variable {V L : Type} [Fintype L] {B : Board V L}

/-- The singleton trial. After using the edge to b the old
vertices have at most one contact for any background blocker.
The partner guard may still have a tip there. -/
structure Opening (B : Board V L) (b : V) where
  live : Finset L
  cut : Finset V
  trial : Trial B live cut
  guard : ∀ l ∈ live, l ∈ B.demands → B.Clear l cut
  old : ∀ l ∈ live, l ∉ B.demands → B.used l cut ≤ 1 + B.useAt l b

def Rich (B : Board V L) (Z : L) (v : V) :=
  ∃ l, l ≠ Z ∧ l ∉ B.demands ∧ 2 ≤ B.useAt l v

theorem Opening.rich {b : V} {Z : L} (A : Opening B b) (trap : B.Trapped)
    (out : Z ∉ A.live) : Rich B Z b := by
  obtain ⟨l,k,d⟩ := A.trial.block trap
  have g : l ∉ B.demands := fun h => d (A.guard l k h)
  have := A.old l k g
  have := B.three d
  exact ⟨l,fun e => out (e ▸ k),g,by omega⟩

/-- Every extra charge is assigned to one end. The auxiliary
charges (second receipts and fourth charges) have disjoint sites.
At an end shared with a direct client they use a second guard tip. -/
structure Edge (B : Board V L) (Z : L) (f e : ℕ) where
  v : Bool → V
  direct : Bool → ℕ
  aux : Bool → ℕ
  df : direct false + direct true = f
  de : aux false + aux true = e
  helper : ∀ i, aux i ≤ 1
  clients : ∀ i, direct i ≤ 2
  pair : ∀ i, direct i = 2 → aux i = 0
  port : C
  hit : ∀ i, B.mark Z port (v i) false = 1
  exactEnds : ∀ v', 0 < B.mark Z port v' false → ∃ i, v i = v'
  single : ∀ v', B.mark Z port v' true = 0
  background : Z ∉ B.demands
  through : Bool → ℕ
  guardSlots : ∀ i, 0 < direct i → direct i + aux i + through i ≤
    ∑ d ∈ B.demands, B.useAt d (v i)
  occupied : ∀ i, 0 < direct i → 0 < aux i →
    ∃ l, l ≠ Z ∧ l ∉ B.demands ∧ 0 < B.useAt l (v i)
  share : ∀ i, 2 ≤ direct i + aux i →
    ∃ A : Opening B (v (!i)), Z ∉ A.live

namespace Edge
variable {Z : L} {f e : ℕ} (A : Edge B Z f e)

theorem endpoint (S : Finset V) (block : ¬ B.Clear Z S) : ∃ i, A.v i ∈ S := by
  obtain ⟨v,m,g⟩ := B.touch block A.port
  rw [Board.wt,A.single,add_zero] at g
  obtain ⟨i,h⟩ := A.exactEnds v g
  exact ⟨i,h.symm ▸ m⟩

theorem slots (i) : 0 < B.useAt Z (A.v i) := by
  have h := B.port_le Z A.port (A.v i)
  rw [Board.wt,A.hit] at h
  omega

theorem guards (i) (l : L) (ne : l ≠ Z) (g : l ∉ B.demands) (d : 0 < A.direct i) :
    B.useAt l (A.v i) + B.useAt Z (A.v i) + A.direct i + A.aux i + A.through i ≤ 4 := by
  have h := B.degree_le (insert l (insert Z B.demands)) (A.v i)
  rw [sum_insert (by simp [ne,g]),sum_insert A.background] at h
  have := A.guardSlots i d
  omega

theorem cap (i) : A.direct i + A.aux i ≤ 2 := by
  have := A.clients i
  have := A.pair i
  have := A.helper i
  omega

theorem far (trap : B.Trapped) (i) (double : 2 ≤ A.direct i + A.aux i)
    (d : 0 < A.direct (!i)) :
    A.direct (!i) + A.aux (!i) = 1 ∧ B.useAt Z (A.v (!i)) = 1 ∧ A.through (!i) = 0 := by
  obtain ⟨O,o⟩ := A.share i double
  obtain ⟨l,h,g,r⟩ := O.rich trap o
  have := A.guards (!i) l h g d
  have := A.slots (!i)
  omega

include A in
theorem three (trap : B.Trapped) : f + e ≤ 3 := by
  have := A.df
  have := A.de
  have := A.cap true
  have := A.cap false
  have := A.helper true
  have k := A.far trap false
  simp only [Bool.not_false] at k
  omega

/-- In a three-charge equality with no shared pair of direct
clients, *every* direct path uses the edge at its tip and has
only one Z contact there. -/
theorem tight (trap : B.Trapped) (high : 3 ≤ f + e)
    (apart : ∀ i, A.direct i ≤ 1) (i) (pos : 0 < A.direct i) :
    B.useAt Z (A.v i) = 1 ∧ A.through i = 0 := by
  have := A.df
  have := A.de
  have := A.helper true
  have := A.helper false
  have := apart true
  have := apart false
  have u := A.far trap true
  have w := A.far trap false
  have s := A.slots i
  have localCap : 0 < A.aux i → B.useAt Z (A.v i) = 1 ∧ A.through i = 0 := by
    intro p
    obtain ⟨l,a,b,g⟩ := A.occupied i pos p
    have := A.guards i l a b pos
    omega
  cases i <;> simp only [Bool.not_false,Bool.not_true] at * <;> omega
end Edge

/-- A shared pair at one end and an auxiliary charge at the
other would leave at most three slots. Expose the three vertices
of the last trial and the available reply to a demand blocker. -/
structure Leaf (B : Board V L) where
  live : Finset L
  cut : Finset V
  trial : Trial B live cut
  mono : ∀ l ∈ live, l ∉ B.demands → B.used l cut ≤ 2
  room : B.room live cut ≤ 3
  reply : ∀ l ∈ live, l ∈ B.demands → ¬ B.Clear l cut →
    ∃ q ∉ cut, Trial B (live.erase l) (insert q cut) ∧ B.room (live.erase l) {q} ≤ 2

theorem Leaf.clear (A : Leaf B) (trap : B.Trapped) : False := by
  obtain ⟨l,k,d⟩ := A.trial.block trap
  have := B.three d
  by_cases g : l ∈ B.demands
  · obtain ⟨q,hq,t,h⟩ := A.reply l k g d
    have := t.need trap
    rw [B.insert_room _ hq] at this
    simp only [Board.room,Board.used,sum_singleton] at h
    have := A.room
    have := B.erase_room k A.cut
    omega
  have := A.mono l k g
  omega

/-- When two clients share a tip, the two singleton trials
exclude a third direct client. At a leaf occupied by another
bill, the last trial above suffices instead. -/
structure Shared (B : Board V L) (f e : ℕ) where
  pair : TripleFourth.Pair B
  third : 2 < f → ∃ m u, (∀ j, pair.leaf j = m ∨ pair.leaf j = u) ∧
    ∀ j l, l ∈ (pair.test false j).live → l ∉ B.demands →
      B.useAt l (pair.leaf j) + 1 + (if pair.leaf false = pair.leaf true then 1 else 0) +
        (if pair.leaf j = m then 2 else 1) ≤ 4
  helper : 0 < e → Nonempty (Leaf B)

theorem shared {f e : ℕ} (A : Shared B f e) (trap : B.Trapped) : f + e ≤ 2 := by
  by_cases h : 0 < e
  · exact ((A.helper h).some.clear trap).elim
  by_contra! low
  obtain ⟨m,u,k,g⟩ := A.third (by omega)
  exact A.pair.noThird trap m u k g

def Second {Z : L} {f e : ℕ} (A : Bool → Edge B Z f e) : Prop :=
  Nonempty (Shared B f e) ∨
    ((A false).port ≠ (A true).port ∧ (∀ j i, (A j).direct i ≤ 1) ∧
     (0 < f → ∃ (t : V) (pick : Bool → Bool),
      (∀ j, 0 < (A j).direct (pick j)) ∧
      (∀ j, (A j).through (pick j) = 0 → (A j).v (pick j) = t)))

/-- Two singleton ports cannot both consume the unique Z contact
at the tip of the same path. Track a single direct path. -/
theorem two {Z : L} {f e : ℕ} (A : Bool → Edge B Z f e) (trap : B.Trapped)
    (data : Second A) : f + e ≤ 2 := by
  rcases data with h|⟨ne,apart,path⟩
  · exact shared h.some trap
  by_contra! big
  have := (A false).de
  have := (A false).helper false
  have := (A false).helper true
  obtain ⟨t,p,d,u⟩ := path (by omega)
  have one (j) := (A j).tight trap big (apart j) _ (d j)
  have same (j) := u j (one j).2
  have h := (one false).1
  rw [same false] at h
  have marks (i) : B.wt Z (A i).port t = 1 := by
    rw [Board.wt,← same i,(A i).hit,(A i).single]
  have b := sum_le_sum_of_subset (f := fun p => B.wt Z p t)
    (subset_univ ({(A false).port,(A true).port} : Finset C))
  rw [sum_pair ne,marks,marks] at b
  unfold Board.useAt at h
  omega

#print axioms Edge.endpoint
#print axioms Edge.three
#print axioms Leaf.clear
#print axioms shared
#print axioms two

/-- A trial leaves a single old position d and at most two
contacts of any one background at the new vertex q. -/
structure Forced (B : Board V L) (d q : V) where
  live : Finset L
  cut : Finset V
  trial : Trial B live cut
  guard : ∀ l ∈ live, l ∈ B.demands → B.Clear l cut
  cap : ∀ l ∈ live, l ∉ B.demands →
    B.used l cut ≤ B.useAt l d + B.useAt l q ∧ B.useAt l d ≤ 1 ∧ B.useAt l q ≤ 2

theorem Forced.hit {d q : V} (T : Forced B d q) (trap : B.Trapped) :
    ∃ l ∈ T.live, l ∉ B.demands ∧ ¬ B.Clear l T.cut ∧
      B.useAt l d = 1 ∧ B.useAt l q = 2 := by
  obtain ⟨l,k,b⟩ := T.trial.block trap
  have g : l ∉ B.demands := fun h => b (T.guard l k h)
  obtain ⟨_,_,_⟩ := T.cap l k g
  have := B.three b
  exact ⟨l,k,g,b,by omega,by omega⟩

/-- Either the two middle edges lead to distinct neighbors, or
the two joining paths through a common neighbor yield the next
three trials. In both cases the same port has one mark at each
of three vertices. The old part of a union may depend on the pair. -/
structure Fan (B : Board V L) (Y : L) where
  q : C → V
  distinct : Function.Injective q
  p : C
  unit : ∀ i, B.wt Y p (q i) = 1
  pair : ∀ i j, i ≠ j → ∃ K S, Y ∈ K ∧
    (∀ v ∈ S, B.wt Y p v = 0) ∧
    Trial B K (insert (q i) (insert (q j) S)) ∧
    B.room (K.erase Y) (insert (q i) (insert (q j) S)) ≤ 2

theorem noFan {Y : L} (A : Fan B Y) (trap : B.Trapped) : False := by
  have pick (i) : ∃ c, B.mark Y A.p (A.q i) c = 1 := by
    have h := A.unit i
    unfold Board.wt at h
    by_cases e : B.mark Y A.p (A.q i) false = 1
    · exact ⟨false,e⟩
    exact ⟨true,by omega⟩
  choose c hc using pick
  obtain ⟨i,j,d,e⟩ : ∃ i j, i ≠ j ∧ c i = c j := by
    by_contra! h
    have inj : Function.Injective c := by
      intro i j eq
      by_contra ne
      exact h i j ne eq
    have := Fintype.card_le_of_injective c inj
    simp [C] at this
  obtain ⟨K,S,k,old,t,r⟩ := A.pair i j d
  have mark (a : C) (b : Bool) (pos : 0 < B.mark Y A.p (A.q a) b) : b = c a := by
    have u := A.unit a
    unfold Board.wt at u
    have w := hc a
    cases b <;> cases h : c a <;> rw [h] at w <;> omega
  have clear : B.Clear Y (insert (A.q i) (insert (A.q j) S)) := by
    refine ⟨A.p,?_⟩
    intro b v m g
    rcases mem_insert.mp m with rfl|m
    · rw [mark i b g,e]
      exact ⟨A.q j,by simp,Ne.symm (A.distinct.ne d),by rw [hc]; decide⟩
    rcases mem_insert.mp m with rfl|m
    · rw [mark j b g,← e]
      exact ⟨A.q i,by simp,A.distinct.ne d,by rw [hc]; decide⟩
    have := old v m
    unfold Board.wt at this
    cases b <;> omega
  obtain ⟨l,m,g⟩ := t.block trap
  have ne : l ≠ Y := by rintro rfl; contradiction
  have := B.erase_room (mem_erase.mpr ⟨ne,m⟩) (insert (A.q i) (insert (A.q j) S))
  have := B.three g
  omega

#print axioms Forced.hit
#print axioms noFan

open TripleMixed
-- BEGIN GENERATED by channel_mixed.py --broad --lean
def moreTriples : List Cut := [
  (0,0,[1057, 32801, 33793, 33824, 33825]),
  (0,2,[33824, 1049632, 1081377, 1082400]),
  (0,2,[33824, 1049632, 1082369, 1082400]),
  (0,1024,[1057, 32801, 33793, 33824, 33825]),
  (0,1024,[1057, 1048609, 1049601, 1049632, 1049633]),
  (0,32768,[1057, 32801, 33793, 33824, 33825]),
  (0,32768,[32801, 1048609, 1081345, 1081376, 1081377]),
  (0,32832,[33793, 1049601, 1049633, 1081345, 1082368, 1082369]),
  (0,33792,[1057, 32801, 33824, 33825, 1049632, 1049633, 1081376, 1081377, 1082400]),
  (0,65536,[1057, 1049632, 1049633, 1081377]),
  (0,65536,[1057, 1049632, 1049633, 1082369]),
  (0,1048576,[1057, 1048609, 1049601, 1049632, 1049633]),
  (0,1048576,[32801, 1048609, 1081345, 1081376, 1081377]),
  (0,1048576,[1048609, 33554465, 34603009, 34603040, 34603041]),
  (0,1048577,[1057, 33824, 33825, 1049632, 1049633, 1081377, 1082400]),
  (0,1048577,[1057, 33824, 33825, 1049632, 1049633, 1082369, 1082400]),
  (0,1048608,[1057, 33824, 33825, 1049632, 1049633, 1082369, 1082400]),
  (0,1048640,[33793, 33825, 1049601, 1081345, 1082368, 1082369]),
  (0,1048640,[1049601, 33555457, 33555489, 34603009, 34604032, 34604033]),
  (0,1049600,[1057, 33824, 33825, 1049632, 1049633, 1081377, 1082400]),
  (0,1049601,[32801, 33793, 33825, 1081345, 1081376, 1081377, 1082368, 1082369, 1082400]),
  (0,1081344,[1057, 33824, 33825, 1049632, 1049633, 1081377, 1082400]),
  (0,1081344,[1057, 33824, 33825, 1049632, 1049633, 1082369, 1082400]),
  (0,33554432,[1048609, 33554465, 34603009, 34603040, 34603041]),
  (0,33554496,[1049601, 1049633, 33555457, 34603009, 34604032, 34604033]),
  (0,33555457,[32801, 33793, 33825, 33587201, 33587232, 33587233, 33588224, 33588225, 33588256]),
  (1024,0,[1057, 32801, 33793, 33824, 33825]),
  (1024,0,[1057, 1048609, 1049601, 1049632, 1049633]),
  (1024,1024,[1057, 32801, 33824, 33825, 1049632, 1049633, 1081376, 1081377, 1082400]),
  (1024,32768,[1057, 32801, 33824, 33825, 1049632, 1049633, 1081376, 1081377, 1082400]),
  (1024,1048577,[32801, 33793, 33825, 1081345, 1081376, 1081377, 1082368, 1082369, 1082400]),
  (1024,33554433,[32801, 33793, 33825, 33587201, 33587232, 33587233, 33588224, 33588225, 33588256]),
  (32768,0,[1057, 32801, 33793, 33824, 33825]),
  (32768,0,[32801, 1048609, 1081345, 1081376, 1081377]),
  (32768,64,[33793, 1049601, 1049633, 1081345, 1082368, 1082369]),
  (32768,1024,[1057, 32801, 33824, 33825, 1049632, 1049633, 1081376, 1081377, 1082400]),
  (32768,32768,[1057, 32801, 33824, 33825, 1049632, 1049633, 1081376, 1081377, 1082400]),
  (1048576,0,[1057, 1048609, 1049601, 1049632, 1049633]),
  (1048576,0,[32801, 1048609, 1081345, 1081376, 1081377]),
  (1048576,0,[1048609, 33554465, 34603009, 34603040, 34603041]),
  (1048576,1,[1057, 33824, 33825, 1049632, 1049633, 1081377, 1082400]),
  (1048576,1,[1057, 33824, 33825, 1049632, 1049633, 1082369, 1082400]),
  (1048576,32,[1057, 33824, 33825, 1049632, 1049633, 1082369, 1082400]),
  (1048576,64,[33793, 33825, 1049601, 1081345, 1082368, 1082369]),
  (1048576,64,[1049601, 33555457, 33555489, 34603009, 34604032, 34604033]),
  (1048576,1024,[1057, 33824, 33825, 1049632, 1049633, 1081377, 1082400]),
  (1048576,1025,[32801, 33793, 33825, 1081345, 1081376, 1081377, 1082368, 1082369, 1082400]),
  (1048576,32768,[1057, 33824, 33825, 1049632, 1049633, 1081377, 1082400]),
  (1048576,32768,[1057, 33824, 33825, 1049632, 1049633, 1082369, 1082400]),
  (1048576,1048576,[1057, 33824, 33825, 1049632, 1049633, 1081377, 1082400]),
  (1048576,1048576,[1057, 33824, 33825, 1049632, 1049633, 1082369, 1082400]),
  (1048576,1049600,[32801, 33793, 33825, 1081345, 1081376, 1081377, 1082368, 1082369, 1082400]),
  (1049600,1,[32801, 33793, 33825, 1081345, 1081376, 1081377, 1082368, 1082369, 1082400]),
  (1049600,1048576,[32801, 33793, 33825, 1081345, 1081376, 1081377, 1082368, 1082369, 1082400]),
  (33554432,0,[1048609, 33554465, 34603009, 34603040, 34603041]),
  (33554432,64,[1049601, 1049633, 33555457, 34603009, 34604032, 34604033]),
  (33554432,1025,[32801, 33793, 33825, 33587201, 33587232, 33587233, 33588224, 33588225, 33588256]),
  (33554432,33555456,[32801, 33793, 33825, 33587201, 33587232, 33587233, 33588224, 33588225, 33588256]),
  (33555456,1,[32801, 33793, 33825, 33587201, 33587232, 33587233, 33588224, 33588225, 33588256]),
  (33555456,33554432,[32801, 33793, 33825, 33587201, 33587232, 33587233, 33588224, 33588225, 33588256])
]
-- END GENERATED

set_option maxHeartbeats 80000000 in
theorem broadPairs : goodCuts.all forced = true := by decide +kernel
set_option maxHeartbeats 80000000 in
theorem broadTriples : moreTriples.all tiny = true := by decide +kernel

#print axioms broadPairs
#print axioms broadTriples

/-- On a normal board the overrun is the direct load, plus extra
receipts of ordinary projections, plus fourth charges on full labels.
Every one of the last two kinds needs the singleton. -/
def Local (V L : Type) [Fintype L] (n : ℕ) (small : Bool) : Prop :=
  ∃ (B : Board V L) (Z : L) (f e : ℕ), B.Trapped ∧ n ≤ f + e ∧
    Nonempty (Edge B Z f e) ∧
    (small = true → ∃ A : Bool → Edge B Z f e, Second A)

theorem localBound {n : ℕ} {small : Bool} (h : Local V L n small) :
    n ≤ if small then 2 else 3 := by
  obtain ⟨B,Z,f,e,t,l,a,b⟩ := h
  cases small
  · exact l.trans (a.some.three t)
  obtain ⟨A,d⟩ := b rfl
  exact l.trans (two A t d)

/-- A five-edge appearance means the other surviving appearance
is monochromatic or empty. Suppressing a split can cost three,
but the two active boards cannot both incur that cost. -/
def Light (V L : Type) [Fintype L] (n : ℕ) := n ≤ 2 ∨ Local V L n true
def Heavy (V L : Type) [Fintype L] (n : ℕ) := n ≤ 3 ∨ Local V L n false

theorem overrun {p q : ℕ}
    (casework : (Light V L p ∧ Heavy V L q) ∨ (Heavy V L p ∧ Light V L q)) :
    p + q ≤ 5 := by
  have light {n : ℕ} : Light V L n → n ≤ 2 := fun h => h.elim id (fun z => localBound z)
  have heavy {n : ℕ} : Heavy V L n → n ≤ 3 := fun h => h.elim id (fun z => localBound z)
  rcases casework with ⟨l,r⟩|⟨l,r⟩
  · have := light l
    have := heavy r
    omega
  have := heavy l
  have := light r
  omega

/-- Include one ordinary allowance per guard, even for a guard
whose projections have been set aside. Extras beyond the first
client on *each* other board are counted separately. -/
theorem exclude {G : Type} (guards : Finset G) (left right : G → ℕ)
    (N : 12 ≤ guards.card) (full other p q : ℕ)
    (paths : 3 * guards.card ≤ full + other + ∑ i ∈ guards, (left i + right i))
    (charges : full + other +
      (∑ i ∈ guards, ((if 0 < left i ∧ 0 < right i then 1 else 0) +
        (left i - 1) + (right i - 1))) ≤ 6 * 3 + p + q)
    (data : (Light V L p ∧ Heavy V L q) ∨ (Heavy V L p ∧ Light V L q)) : False := by
  have one (i : G) (_ : i ∈ guards) :
      left i + right i ≤ 1 + ((if 0 < left i ∧ 0 < right i then 1 else 0) +
        (left i - 1) + (right i - 1)) := by
    split <;> omega
  have r := sum_le_sum one
  conv_rhs at r => rw [sum_add_distrib,sum_const,show guards.card • (1 : ℕ) = guards.card by simp]
  have := overrun data
  omega

/-- A split guard has two proper projections. On a monochromatic
board a three-edge one costs at most one. On a mixed board a
three-edge one costs at most two, any larger one at most four. -/
theorem splitCost (a b p q : ℕ) (sizes : a + b ≤ 6)
    (first : p ≤ if a ≤ 2 then 0 else if a = 3 then 1 else 2)
    (second : q ≤ if b ≤ 2 then 0 else if b = 3 then 2 else 4) :
    p + q ≤ 1 + 3 := by split_ifs at * <;> omega

#print axioms localBound
#print axioms overrun
#print axioms exclude
#print axioms splitCost

/-- At 113 rows the three full omissions force the monochromatic
palette. This stops at the input to the local board cases. -/
theorem rows (P : L → C → Prop) (F : Finset L)
    (red : TripleStars.Reduced P F V) (present : ∀ l ∈ F, ∃ z, P l z)
    (r terminals guards spare : ℕ)
    (account : terminals + 6 * (guards + F.card) + spare = r)
    (t : 15 ≤ terminals) (top : terminals ≤ 18) (g : 12 ≤ guards)
    (more : terminals < 18 → 14 ≤ guards)
    (low : r ≤ 113) :
    terminals = 18 ∧ guards = 12 ∧ F.card = 3 ∧ spare ≤ 5 ∧
      (∀ l ∈ F, (TripleStars.colors P l).card = 1) := by
  obtain ⟨lo,rigid⟩ := TripleStars.rigid P F red present
  exact ⟨by omega,by omega,by omega,by omega,rigid (by omega)⟩

theorem boundary (r stationary selectors : ℕ) (low : 114 ≤ r)
    (pairs : r ≤ 3 * stationary - 3) (slots : r ≤ 6 * selectors)
    (at58 : stationary + selectors = 58) :
    stationary = 39 ∧ selectors = 19 ∧ r = 114 := by omega


/-- At equality the per-color stationary capacity is tight. -/
theorem colors (a b c : ℕ) (all : a + b + c = 114)
    (x : 2*a + 1 ≤ 2*39) (y : 2*b + 1 ≤ 2*39) (z : 2*c + 1 ≤ 2*39) :
    a = 38 ∧ b = 38 ∧ c = 38 := by omega

/-- Once the three-extra case has been excluded, equality leaves
four full extras. At most two of them can be mixed. -/
theorem saturated (P : L → C → Prop) (F : Finset L)
    (red : TripleStars.Reduced P F V) (present : ∀ l ∈ F, ∃ z, P l z)
    (guards : ℕ) (many : 12 ≤ guards) (total : guards + F.card = 16)
    (three : F.card = 3 → (∀ l ∈ F, (TripleStars.colors P l).card = 1) →
      2 * guards ≤ 23) :
    guards = 12 ∧ F.card = 4 ∧
      (∑ l ∈ F, (TripleStars.colors P l).card) ≤ 6 ∧
      (F.filter fun l => 2 ≤ (TripleStars.colors P l).card).card ≤ 2 := by
  obtain ⟨lo,rigid⟩ := TripleStars.rigid P F red present
  have four : F.card = 4 := by
    by_contra ne
    have := three (by omega) (rigid (by omega))
    omega
  have count := TripleStars.omissions P F red
  have one (l) (m : l ∈ F) : 1 + (if 2 ≤ (TripleStars.colors P l).card then 1 else 0) ≤
      (TripleStars.colors P l).card := by
    obtain ⟨z,h⟩ := present l m
    have pos : 0 < (TripleStars.colors P l).card :=
      card_pos.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,h⟩⟩
    split <;> omega
  have c := sum_le_sum one
  rw [sum_add_distrib,← sum_filter] at c
  simp at c
  omega

#print axioms saturated
#print axioms rows
#print axioms boundary
#print axioms colors
end TripleFifth
