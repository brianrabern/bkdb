import TripleGrowth

/-! Four uses on three ports. See TRIANGLE_FOUR.md for the graph
interpretation of the local certificates below. -/
namespace TripleFour
open Finset TripleGrowth
open scoped Classical

/-- A four-use label can coexist with any number of other short
labels and with full extras sharing a common color. -/
theorem short {V L : Type} [Fintype L] (D : Scene V L) (x : L) (z : C)
    (uses : D.uses x = 2+1+1) (others : ∀ l, l ≠ x → D.Extra l → D.palette l z) :
    ∃ K S, (D.board z).Separates K S := by
  apply D.common z
  intro l hl
  exact others l (by rintro rfl; have := hl.1; omega) hl

/-- The spare contact at a path middle cannot be another guard tip.
In the only relay case, adding w needs the original guard at the
middle and twice at w. Retiring it through its tip leaves at most
one contact at w and one at the tip. -/
theorem noRelay (old fresh other tip : ℕ)
    (need : 3 ≤ old + fresh) (left : old ≤ 1) (alone : fresh ≤ 2)
    (next : old = 1 → fresh + other ≤ 3 ∧ tip ≤ 1 ∧ 3 ≤ other + tip) : False := by
  obtain ⟨_,_,_⟩ := next (by omega)
  omega

/-- At most one of three outside middles can be on an edge that
has to stay outside. With three tips inside and one old contact,
two trials are therefore forced to have the same blocker. -/
theorem twoTrials {L : Type} (avoid : Finset C) (k : C → L) (cost : C → ℕ)
    (bad : avoid.card ≤ 1)
    (trial : ∀ i ∉ avoid, 1 ≤ cost i)
    (old : ∀ i j, i ∉ avoid → j ∉ avoid → k i ≠ k j → cost i + cost j ≤ 1) :
    ∃ i j, i ≠ j ∧ i ∉ avoid ∧ j ∉ avoid ∧ k i = k j := by
  have n : 1 < (univ \ avoid).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ]
    have : Fintype.card C = 3 := rfl
    omega
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp n
  have a := (mem_sdiff.mp hi).2
  have b := (mem_sdiff.mp hj).2
  refine ⟨i,j,ne,a,b,?_⟩
  by_contra d
  have := trial i a
  have := trial j b
  have := old i j a b d
  omega

/-- A state has two choices on either side. A blocking background
label needs one old contact and two at the new vertex. A row can
spend its old contact once, a column its two new contacts once. -/
structure Trials (L : Type) where
  live : Finset L
  block : Bool → Bool → L
  active : ∀ i j, block i j ∈ live
  old : Bool → L → ℕ
  fresh : Bool → L → ℕ
  need : ∀ i j, 3 ≤ old i (block i j) + fresh j (block i j)
  oldLe : ∀ i l, old i l ≤ 1
  freshLe : ∀ j l, fresh j l ≤ 2
  row : ∀ i l k, l ≠ k → old i l + old i k ≤ 1
  col : ∀ j l k, l ≠ k → fresh j l + fresh j k ≤ 2

namespace Trials
variable {L : Type} (D : Trials L)

def winner := D.block false false

theorem common : ∀ i j, D.block i j = D.winner := by
  have exactUse (i j) :
      D.old i (D.block i j) = 1 ∧ D.fresh j (D.block i j) = 2 := by
    have := D.need i j
    have := D.oldLe i (D.block i j)
    have := D.freshLe j (D.block i j)
    omega
  intro i j
  have e : D.block i j = D.block i false := by
    by_contra h
    have := D.row i _ _ h
    have := exactUse i j
    have := exactUse i false
    omega
  rw [e,winner]
  by_contra h
  have := D.col false _ _ h
  have := exactUse i false
  have := exactUse false false
  omega

/-- Both old contacts must use the same remaining port. -/
theorem samePort (p : Bool → C) (u v : C) (diff : u ≠ v)
    (miss : ∀ i, p i ≠ u ∧ p i ≠ v) : p false = p true := by
  have := miss false
  have := miss true
  unfold C at *
  omega

/-- The two contacts either join the old choices, or the two
edges continue to another four trials with this label retired.
In a trap a join would have to leave three spare incidences. -/
theorem descent (valid : Trials L → Prop)
    (next : ∀ E : Trials L, valid E → (∀ i j, E.block i j = E.winner) →
    (∃ free : ℕ, free ≤ 1 ∧ 3 ≤ free) ∨
    ∃ F : Trials L, valid F ∧ F.live ⊆ E.live.erase E.winner)
    (start : Trials L) (init : valid start) : False := by
  suffices h : ∀ n : ℕ, ∀ E : Trials L, valid E → E.live.card ≤ n → False from h _ start init le_rfl
  intro n
  induction n with
  | zero =>
    intro E _ le
    have := card_pos.mpr (show E.live.Nonempty from ⟨_,E.active false false⟩)
    omega
  | succ n ih =>
    intro E ok le
    rcases next E ok E.common with ⟨_,a,b⟩ | ⟨F,vf,sub⟩
    · omega
    have := card_le_card sub
    have := card_erase_add_one (show E.winner ∈ E.live from E.active false false)
    exact ih F vf (by omega)

end Trials

/-- A single contact into another client. The initial path has one
spare contact in all, since one end has four known incidences and
the other has three. A new monochromatic blocker cannot collect
three contacts. A demand blocker must use two tips at the new site.
Retire it there. If the other edge joins both candidate middles,
both are full. -/
theorem noOccupied (guard : Prop) (old fresh y : ℕ)
    (room : old ≤ 1) (need : 3 ≤ old+fresh)
    (mono : ¬ guard → fresh ≤ 1)
    (tips : guard → fresh ≤ 2)
    (extend : guard → fresh = 2 → ∃ left right middle : ℕ,
      left ≤ 1 ∧ right + y + fresh ≤ 4 ∧
      1 ≤ y ∧ middle ≤ 1 ∧ (y = 1 → middle = 0) ∧
      3 ≤ left + right + middle) : False := by
  have g : guard := by by_contra h; have := mono h; omega
  have := tips g
  obtain ⟨l,r,m,_,_,_,_,_,_⟩ := extend g (by omega)
  omega

/-- A two-tip group has one or two contacts at each middle.
The two one-contact middles exhaust their port. With one single
and one double middle, five contacts and a free end cost six. -/
theorem pairCost (a b tip spare : ℕ)
    (ma : 1 ≤ a ∧ a ≤ 2) (mb : 1 ≤ b ∧ b ≤ 2)
    (t : tip = 2)
    (third : a = 1 → b = 1 → False)
    (leaves : a+b = 3 → 1 ≤ spare)
    :
    6 ≤ a+b+tip+spare ∧
      (a+b+tip+spare = 6 → (a = 2 ∧ b = 2 ∧ spare = 0) ∨ (a+b = 3 ∧ spare = 1)) := by
  by_cases h : a = 1
  · have : b ≠ 1 := third h
    have := leaves (by omega)
    omega
  by_cases k : b = 1
  · have := leaves (by omega)
    omega
  omega

/-- A tight double group has two contacts of each port, and no
internal edge. Pick a port that hits one given path just once.
If the two outgoing edges meet, the union trial has no old room.
Otherwise the single-contact trial goes to an occupied endpoint. -/
theorem tightPair (c : C → ℕ) (each : ∀ i, 1 ≤ c i)
    (total : c 0 + c 1 + c 2 ≤ 4)
    (trial : ∀ i, c i = 1 → False) : False := by
  have h (i : C) : 2 ≤ c i := by
    have := each i
    have ne : c i ≠ 1 := trial i
    omega
  have := h 0
  have := h 1
  have := h 2
  omega

/-- With both endpoints occupied each of the three enlargements
must spend the two remaining slots of the old path in one color.
Applying this at both ends of a connecting edge forces the same
label at all four vertices. -/
theorem adjacent {L : Type} (p q : L) (slots : L → ℕ)
    (first : 1 ≤ slots p) (second : 1 ≤ slots q)
    (cap : p ≠ q → slots p + slots q ≤ 1) : p = q := by
  by_contra h
  have := cap h
  omega

/-- Four contacts on three ports leave a port with just one
contact, so one last vertex suffices. -/
theorem finish (c : C → ℕ) (each : ∀ i, 1 ≤ c i)
    (total : c 0 + c 1 + c 2 ≤ 4)
    (last : ∀ i, c i = 1 → ∃ fresh : ℕ, fresh ≤ 2 ∧ 3 ≤ fresh) : False := by
  apply tightPair c each total
  intro i hi
  obtain ⟨_,_,_⟩ := last i hi
  omega

/-- The union of four paths is either too expensive or tight at
all four. The equality case is tested at the endpoints of one edge. -/
theorem fourClients {I : Type} [Fintype I] (clients ends : I → ℕ)
    (four : ∑ i, clients i = 4) (bound : ∑ i, ends i ≤ 12)
    (cost : ∀ i, 3*clients i ≤ ends i)
    (tight : (∀ i, 3*clients i = ends i) → False) : False := by
  apply tight
  intro i
  have all := sum_le_sum (s := univ.erase i) (fun j _ => cost j)
  have := add_sum_erase univ clients (mem_univ i)
  have := add_sum_erase univ ends (mem_univ i)
  simp [Nat.succ_mul,sum_add_distrib] at all
  have := cost i
  omega


/-- A port that touches a tight pair at just the tip cannot go
to a vertex doubled on this port in a different tight group.
A doubled tip uses both contacts. A doubled middle forces the tip
to cover the other two ports, so its mate must also hit this one. -/
theorem doubled (t m n : ℕ) (cap : t+m+n = 3)
    (twice : t = 2 ∨ m = 2)
    (tip : t = 2 → m = 0 ∧ n = 0)
    (mid : m = 2 → t = 0 ∧ n = 2) : False := by
  rcases twice with h | h
  · obtain ⟨_,_⟩ := tip h
    omega
  · obtain ⟨_,_⟩ := mid h
    omega

/-- Two mixed paths with a common tip require a double port at
their middles. A four-use label then has singleton ports at the
tip. The two outgoing trials cannot persist on a finite board. -/
theorem noBonus {L : Type} (n : C → ℕ) (size : n 0+n 1+n 2 ≤ 4)
    (middles : 2 ≤ n 0) (tip : 1 ≤ n 1 ∧ 1 ≤ n 2)
    (valid : Trials L → Prop)
    (start : n 1 = 1 → n 2 = 1 → ∃ E, valid E)
    (next : ∀ E : Trials L, valid E → (∀ i j, E.block i j = E.winner) →
      (∃ free : ℕ, free ≤ 1 ∧ 3 ≤ free) ∨
      ∃ F : Trials L, valid F ∧ F.live ⊆ E.live.erase E.winner) : False := by
  obtain ⟨E,ok⟩ := start (by omega) (by omega)
  exact Trials.descent valid next E ok

/-- Per-board loads include the bonus for a guard receiving on
both other boards. -/
theorem load (r f d : ℕ) (large : f ≤ 3) (small : r ≤ 4 → f ≤ 2)
    (pairs : 2*d ≤ f) (third : 0 < d → f ≤ 2) (shortPort : r ≤ 4 → d = 0) :
    f+d ≤ 3 ∧ (r ≤ 4 → f+d ≤ 2) := by
  by_cases h : d = 0
  · simp [h,large]; exact small
  have := third (by omega)
  exact ⟨by omega,fun s => by have := shortPort s; omega⟩

/-- Two full monochromatic extras and one short monochromatic extra. -/
theorem allMono (N u v w : ℕ) (many : 12 ≤ N) (left : 2*N ≤ u+v+w)
    (one : u ≤ 2*3) (two : v ≤ 2*3) (four : w ≤ 2*2) : False := by omega

/-- The four-use label is either active on board zero, with at
most two units on the good boards, or has at most four there
and is absent on board zero. -/
theorem mixed (a n x y z g : ℕ) (many : 4 ≤ a) (others : 8 ≤ n)
    (count : a+2*n ≤ x+y+z+g)
    (mono : x ≤ 2*3) (boardZero : y ≤ 5) (proj : g ≤ 3)
    (four : z ≤ 3+2) : False := by omega

/-- Two full monochromatic labels and a two-color four-use label.
When both full labels survive on the mixed board, the other two
boards together see only two full projections. -/
theorem twoMono (a n b : ℕ) (others : 8 ≤ n)
    (num : b ≤ 2)
    (count : a+2*n ≤ 5*b + 3*(4-b) + 3 + 1)
    (good : 3*n ≤ n + 2*a + 3*(4-b) + 1) : False := by omega

/-- A short support can be suppressed. Its freed allowance covers
even the old bonuses for projecting guards with splits. -/
theorem suppression (s charge : ℕ) (supports : 2*(s-1) ≤ s)
    (bonus : charge ≤ s) : charge ≤ 2 := by omega

/-- At least three clients would already need nine ends. -/
theorem smallLabel {I : Type} [Fintype I] (clients ends : I → ℕ)
    (bound : ∑ i, ends i ≤ 8)
    (cost : ∀ i, 3*clients i ≤ ends i) : ∑ i, clients i ≤ 2 := by
  have h := sum_le_sum (s := univ) (fun i _ => cost i)
  simp [Nat.succ_mul,sum_add_distrib] at h
  omega

/-- Every monochromatic extra has at most two active boards.
This gives N ≤ 3e for any number of such extras. -/
theorem monoFamily {L : Type} [Fintype L] (N : ℕ) (p q : L → ℕ)
    (cover : 2*N ≤ ∑ i, (p i + q i))
    (hp : ∀ i, p i ≤ 3) (hq : ∀ i, q i ≤ 3) :
    N ≤ 3*Fintype.card L := by
  have h := sum_le_sum (s := univ)
    (fun i _ => show p i + q i ≤ 6 from Nat.add_le_add (hp i) (hq i))
  have t : ∑ _ : L, (6 : ℕ) = 6*Fintype.card L := by
    simp [Nat.mul_comm]
  omega

#print axioms monoFamily
#print axioms short
#print axioms twoTrials
#print axioms Trials.descent
#print axioms noBonus
#print axioms smallLabel
#print axioms suppression
#print axioms noOccupied
#print axioms fourClients
#print axioms load
#print axioms allMono
#print axioms mixed
#print axioms twoMono
end TripleFour
