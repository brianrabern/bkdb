import TripleDeficit
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! Reopening any number of marks in the fourth-color Hall argument.
The row type is restricted to the current plan. All old slot names
are retained when rows are restored. See docs/TRIANGLE_REOPEN.md. -/
namespace TripleDeficit.Reopen
open Finset
variable {R S : Type*} [DecidableEq R] [DecidableEq S]
  {N : R → Finset S} {A B C X P Y : Finset R} {d k : ℕ}

def Bound (N : R → Finset S) (B : Finset R) (d : ℕ) :=
  ∀ Y ⊆ B, Y.card ≤ (Y.biUnion N).card + d

def Independent (N : R → Finset S) (A X : Finset R) (d : ℕ) :=
  ∀ Y ⊆ A, Disjoint Y X → Y.card + X.card ≤ (Y.biUnion N).card + d

def FreeRow (N : R → Finset S) (A : Finset R) (d : ℕ) (x : R) :=
  ∀ Y, Tight N A d Y → x ∉ Y → ∀ y ∈ A, y ≠ x → y ∈ Y

/-- One row not missed along with any other row suffices for a pair. -/
theorem pair {x y : R} (top : Top N A d) (mx : x ∈ A) (my : y ∈ A)
    (ne : x ≠ y) (h : FreeRow N A d x) :
    Independent N A {x,y} (d+1) := by
  intro Z sub dis
  have no : x ∉ Z := fun m => disjoint_left.mp dis m (by simp)
  have ny : y ∉ Z := fun m => disjoint_left.mp dis m (by simp)
  have strict := proper_of_miss sub mx no
  have le := top.2 _ strict
  have n : Z.card ≠ (Z.biUnion N).card + d :=
    fun eq => ny (h Z ⟨strict,eq⟩ no y my ne.symm)
  rw [card_pair ne]
  omega

/-- It is enough to test independence in one maximizing set, even
when there are many other maximizers. -/
theorem local_test (base : Bound N B d) (sub : A ⊆ B)
    (sat : A.card = (A.biUnion N).card + d)
    (ok : Independent N A X d) : Independent N B X d := by
  intro Z m dis
  have cap := base (A ∪ Z) (union_subset sub m)
  have inside := ok (A ∩ Z) inter_subset_left
    (Disjoint.mono_left inter_subset_right dis)
  have rows := card_union_add_card_inter A Z
  have slots := count N A Z
  omega

/-- A simultaneous change on any collection of spent cliques.
X is the set newly covered, P the set restored. -/
theorem exchange (base : Bound N B d) (sub : A ⊆ B)
    (sat : A.card = (A.biUnion N).card + d)
    (ok : Independent N A X d)
    (moves : C ⊆ (B \ X) ∪ P) (size : P.card ≤ X.card) :
    Bound N C d := by
  intro Y m
  have inc : Y \ P ⊆ B \ X := by
    intro i hi
    obtain ⟨u,n⟩ := mem_sdiff.mp hi
    exact (mem_union.mp (moves (m u))).resolve_right n
  have a := local_test base sub sat ok (Y \ P) (Subset.trans inc sdiff_subset)
    (Disjoint.mono_left inc sdiff_disjoint)
  have b := card_le_card (biUnion_subset_biUnion_of_subset_left N
    (show Y \ P ⊆ Y from sdiff_subset))
  have l := card_le_card (show Y ⊆ (Y \ P) ∪ P from by
    intro i hi
    by_cases h : i ∈ P
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_sdiff.mpr ⟨hi,h⟩))
  have u := card_union_le (Y \ P) P
  omega

/-- Every maximizing set after an exact exchange must use all
the restored rows. -/
theorem mandatory (ok : Independent N B X d)
    (moves : C ⊆ (B \ X) ∪ P) (size : P.card ≤ X.card)
    (m : Y ⊆ C) (hit : Y.card = (Y.biUnion N).card + d) :
    P ⊆ Y := by
  have inc : Y \ P ⊆ B \ X := by
    intro i hi
    obtain ⟨u,n⟩ := mem_sdiff.mp hi
    exact (mem_union.mp (moves (m u))).resolve_right n
  have a := ok (Y \ P) (Subset.trans inc sdiff_subset)
    (Disjoint.mono_left inc sdiff_disjoint)
  have b := card_le_card (biUnion_subset_biUnion_of_subset_left N
    (show Y \ P ⊆ Y from sdiff_subset))
  have e := card_sdiff_add_card_inter Y P
  have l : Y ∩ P = P :=
    eq_of_subset_of_card_le inter_subset_right (by omega)
  exact fun _ h => inter_subset_left (l.symm ▸ h)


omit [DecidableEq R] in
/-- Every simultaneous operation deleting 2k rows in the original
maximizer and taking away their k slots loses at most k in deficiency. -/
theorem floor {M : R → Finset S} {D : ℕ}
    (sat : A.card = (A.biUnion N).card + D)
    (rows : Y.card + 2*k = A.card)
    (slots : (Y.biUnion M).card + k ≤ (A.biUnion N).card)
    (sub : Y ⊆ B) (cap : Bound M B d) :
    D ≤ d+k ∧ (D = d+k → Y.card = (Y.biUnion M).card + d) := by
  have := cap _ sub
  omega

/-- A minimal maximizer is contained in every maximizer. -/
theorem nested (top : Top N A d) (cap : Bound N B (d+1)) (sub : A ⊆ B)
    (m : Y ⊆ B) (eq : Y.card = (Y.biUnion N).card + (d+1)) :
    A ⊆ Y := by
  by_contra h
  have p : A ∩ Y ⊂ A := ⟨inter_subset_left,fun f => h (Subset.trans f inter_subset_right)⟩
  have l := top.2 _ p
  have b := cap _ (union_subset sub m)
  have c := count N A Y
  have v := card_union_add_card_inter A Y
  have := top.1
  omega

/-- The extra unit in an exceptional group can be paid entirely
from missing contacts. Three times the number of missing unspent
contacts suffices, with one unit per missing spent contact. -/
theorem group_charge {r a g l x : ℕ} (many : 2 ≤ x)
    (eq : x = r+a+1) (degree : 3*r+6*a ≤ 3*x+g+l)
    (forest : g = 0 → 2*r < x)
    (six : 0 < a → 6 ≤ x+l) :
    3*x ≤ 3*r+3*a+3*g+l := by omega

/-- Tight-set budget with separate losses l0,l1 for spent slots
meeting U and for the other active spent slots. -/
theorem pressure {b r a D n sig g0 g1 l0 l1 w u rw aw r0 a0 h : ℕ}
    (size : n = 2*b+r+a+D)
    (singles : sig+3*D+g0+g1+l0+l1 ≤ 2*b+3*a)
    (rows : n ≤ sig+w+u)
    (slots : rw+r0 ≤ r) (spent : aw+a0 ≤ a)
    (groups : 3*w ≤ 3*rw+3*aw+3*g1+l1)
    (rest : u ≤ r0+2*a0)
    (crowded : u ≤ h+r0+g0) :
    24*D+6*l0+4*l1 ≤ 3*h+18*a := by omega

/-- A single incidence at a port can be paid for by the missing
contact. On a repeated port optimality pays for both at once. -/
theorem port_charge {heavy uses weight : ℕ}
    (cap : uses ≤ 2) (members : heavy ≤ uses)
    (swap : uses = 2 → 0 < heavy → heavy ≤ weight) :
    heavy+uses ≤ 2+weight := by omega

/-- Sum over the three unmarked ports per spent clique and compare
with the total number of seats lost to the other deleted pairs. -/
theorem rearranged {D k a h l0 l1 wt : ℕ}
    (ledger : 6*D+l0+l1 ≤ 6*a)
    (demand : 24*D+6*l0+4*l1 ≤ 3*h+18*a)
    (charge : 2*h ≤ l0+3*wt)
    (cost : wt+6*a ≤ l0+l1+6*k) :
    9*D+2*a ≤ 9*k := by omega

theorem initial {D d a k b m : ℕ}
    (base : D = d+k) (floor : 4 ≤ d) (paid : 5 ≤ a)
    (turn : 9*d+2*a ≤ 9*k) (capacity : 3*D ≤ 2*b)
    (marks : 4*b+D ≤ 2*m) :
    d+2 ≤ k ∧ 10 ≤ D ∧ 15 ≤ b ∧ 35 ≤ m := by omega

#print axioms pair
#print axioms exchange
#print axioms mandatory
#print axioms nested
#print axioms group_charge
#print axioms pressure
#print axioms rearranged
#print axioms initial
end TripleDeficit.Reopen
