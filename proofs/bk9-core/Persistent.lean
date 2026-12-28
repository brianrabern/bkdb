import Splice
import Mathlib.Data.Fin.VecNotation

/-! A persistent walk even with four contacts per low and two per port.
A different low color solves the instance. -/
namespace Fork.Example
open Function Relation
abbrev Row := Fin 8
abbrev Index := Fin 3

def ports : Index → C → Finset Row :=
  ![![{0,7},{1,3},{2,6},{4,5}],
    ![{0,7},{1,6},{2,5},{3,4}],
    ![{0,6},{1,7},{2,5},{3,4}]]

def ban : Row → C := ![0,0,1,1,2,2,3,3]

theorem full : (∀ q i, (ports q i).card = 2) ∧
    (∀ q v, ∃ i, v ∈ ports q i) ∧
    (∀ q v i j, v ∈ ports q i → v ∈ ports q j → i = j) ∧
    (∀ i, (Finset.univ.filter fun v => ban v = i).card = 2) := by
  decide

def B : Board Row Index where
  clique q := ⟨ports q,fun i => (full.1 q i).le,fun {v i j} => full.2.2.1 q v i j⟩
  allow v c := v = 0 ∨ v = 1 ∨ c ≠ ban v

def left : Row → C := ![1,0,2,2,3,3,1,2]
def right : Row → C := ![0,1,2,2,3,3,1,2]
def third : Row → C := ![1,1,0,2,3,3,1,2]

def first : Index → C → C := ![![0,1,3,2],![3,2,0,1],![2,3,0,1]]
def second : Index → C → C := ![![1,0,3,2],![3,2,0,1],![2,3,0,1]]
def last : Index → C → C := fun _ => ![0,3,2,1]

def A : B.Solution where
  f := left
  π := first
  legal := by change ∀ v, v = 0 ∨ v = 1 ∨ left v ≠ ban v; decide
  inj := by unfold Injective; decide
  ok := by change ∀ q i v, v ∈ ports q i → left v ≠ first q i; decide

def D : B.Solution where
  f := right
  π := second
  legal := by change ∀ v, v = 0 ∨ v = 1 ∨ right v ≠ ban v; decide
  inj := by unfold Injective; decide
  ok := by change ∀ q i v, v ∈ ports q i → right v ≠ second q i; decide

theorem ends : (∀ v, left v = ban v ↔ v = 1) ∧
    (∀ v, right v = ban v ↔ v = 0) ∧
    (∀ v, v ≠ 0 → v ≠ 1 → left v = right v) ∧
    (∀ v, v ≠ 0 → v ≠ 1 → v ≠ 2 → third v = right v) := by decide

theorem solved : (∀ v, third v ≠ ban v) ∧
    (∀ q, Injective (last q)) ∧ ∀ q, (B.clique q).Fits third (last q) := by
  refine ⟨by decide,by unfold Injective; decide,?_⟩
  change ∀ q i v, v ∈ ports q i → third v ≠ last q i
  decide

private theorem front (π : C → C) (d : Injective π)
    (m : π 2 ≠ 2) (n : π 2 ≠ 3) (r : π 3 ≠ 2) (s : π 3 ≠ 3) :
    (π 0 = 2 ∧ π 1 = 3) ∨ (π 0 = 3 ∧ π 1 = 2) := by
  have a := d.ne (show (0 : C) ≠ 1 by decide)
  have b := d.ne (show (0 : C) ≠ 2 by decide)
  have c := d.ne (show (0 : C) ≠ 3 by decide)
  have e := d.ne (show (1 : C) ≠ 2 by decide)
  have f := d.ne (show (1 : C) ≠ 3 by decide)
  have g := d.ne (show (2 : C) ≠ 3 by decide)
  exact (show ∀ w x y z : C, w ≠ x → w ≠ y → w ≠ z → x ≠ y → x ≠ z → y ≠ z →
      y ≠ 2 → y ≠ 3 → z ≠ 2 → z ≠ 3 →
      (w = 2 ∧ x = 3) ∨ (w = 3 ∧ x = 2) by decide) _ _ _ _ a b c e f g m n r s

/-- The last two cliques force rows 0 and 1 into {0,1}.
The first clique forbids (1,1), even with all its colors reopened. -/
theorem frozen (H : B.Solution) (fix : ∀ v, v ≠ 0 → v ≠ 1 → H.f v = left v) :
    H.f 0 = 0 ∨ H.f 1 = 0 := by
  have atRow (q : Index) (i : C) (v : Row) (m : v ∈ ports q i)
      (x : v ≠ 0) (y : v ≠ 1) : H.π q i ≠ left v := by
    rw [← fix v x y]
    exact Ne.symm (H.ok q i v m)
  have z := front (H.π 1) (H.inj 1) (atRow 1 2 2 (by decide) (by decide) (by decide))
    (atRow 1 2 5 (by decide) (by decide) (by decide))
    (atRow 1 3 3 (by decide) (by decide) (by decide))
    (atRow 1 3 4 (by decide) (by decide) (by decide))
  have t := front (H.π 2) (H.inj 2) (atRow 2 2 2 (by decide) (by decide) (by decide))
    (atRow 2 2 5 (by decide) (by decide) (by decide))
    (atRow 2 3 3 (by decide) (by decide) (by decide))
    (atRow 2 3 4 (by decide) (by decide) (by decide))
  have f1 := z.resolve_left (fun h => atRow 1 0 7 (by decide) (by decide) (by decide) h.1)
  have f2 := t.resolve_right (fun h => atRow 2 1 7 (by decide) (by decide) (by decide) h.2)
  have x3 := H.ok 1 0 0 (by decide)
  have y2 := H.ok 1 1 1 (by decide)
  have x2 := H.ok 2 0 0 (by decide)
  have y3 := H.ok 2 1 1 (by decide)
  by_contra! neg
  rw [f1.1] at x3
  rw [f1.2] at y2
  rw [f2.1] at x2
  rw [f2.2] at y3
  have one : ∀ c : C, c ≠ 0 → c ≠ 2 → c ≠ 3 → c = 1 := by decide
  have x1 := one _ neg.1 x2 x3
  have y1 := one _ neg.2 y2 y3
  have a := H.ok 0 0 0 (by decide)
  have b := H.ok 0 1 1 (by decide)
  have c : H.π 0 0 ≠ 2 := atRow 0 0 7 (by decide) (by decide) (by decide)
  have e : H.π 0 1 ≠ 2 := atRow 0 1 3 (by decide) (by decide) (by decide)
  have f : H.π 0 2 ≠ 2 := atRow 0 2 2 (by decide) (by decide) (by decide)
  have g : H.π 0 2 ≠ 1 := atRow 0 2 6 (by decide) (by decide) (by decide)
  have d01 := (H.inj 0).ne (show (0 : C) ≠ 1 by decide)
  have d02 := (H.inj 0).ne (show (0 : C) ≠ 2 by decide)
  have d12 := (H.inj 0).ne (show (1 : C) ≠ 2 by decide)
  rw [x1] at a
  rw [y1] at b
  exact (show ∀ x y z : C, 1 ≠ x → 1 ≠ y → x ≠ 2 → y ≠ 2 → z ≠ 2 → z ≠ 1 →
    x ≠ y → x ≠ z → y ≠ z → False by decide) _ _ _ a b c e f g d01 d02 d12

theorem persistent (H K : B.Solution) (l : H.f = left) (r : K.f = right) :
    ReflTransGen (Board.Link H K) 0 1 := by
  by_contra no
  obtain ⟨R,T,m,n,h⟩ := (Board.criterion H K 0 1).mpr no
  have fix (v : Row) (x : v ≠ 0) (y : v ≠ 1) : T.f v = left v := by
    by_cases z : R v
    · rw [h.1 v z,l]
    rw [h.2.1 v z,r,ends.2.2.1 v x y]
  have stuck := frozen T fix
  rw [h.1 0 m,h.2.1 1 n,l,r] at stuck
  exact (show ¬ (left 0 = 0 ∨ right 1 = 0) by decide) stuck

theorem unavoidable : ReflTransGen (Board.Link A D) 0 1 :=
  persistent A D rfl rfl

end Fork.Example
