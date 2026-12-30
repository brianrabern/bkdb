import BoundaryRelay

/-! # At most two deficient ends can meet a connected zero region -/
namespace ThreeEdges.Boundary
open Function Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest ThreeEdges.Fours ThreeEdges.Bits
open scoped Classical
variable {V T : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D H S L : Finset V} {x y : V} {w : V → ℤ} {a : ℕ} {c d : V → ℕ} {P R : Finset V} {z r : V}


omit [DecidableEq V] in
theorem two_changes (nx : w x ≠ 0) {A B C F : ℕ} (hx : A < 4) (hr : C < 4) (b : A ≠ C)
    (eq : ∀ a : ℕ, a < 4 →
      (if A = a then w x else 0) + (if B = a then w y else 0) =
      (if C = a then w x else 0) + (if F = a then w y else 0)) :
    (A = B ∧ w x = -w y) ∨ (C = B ∧ w x = w y) := by
  have g := eq _ hx
  have f := eq _ hr
  by_cases a : A = B
  · left
    refine ⟨a,?_⟩
    rw [ite_eq_left rfl,ite_eq_left a.symm,ite_eq_right b.symm] at g
    split at g <;> omega
  right
  rw [ite_eq_left rfl,ite_eq_right (Ne.symm a),ite_eq_right b.symm] at g
  have v : F = A := by by_contra no; simp [no,nx] at g
  rw [ite_eq_left v] at g
  rw [ite_eq_right b,ite_eq_left rfl,ite_eq_right (show F ≠ C by rwa [v])] at f
  refine ⟨?_,by omega⟩
  by_contra no
  rw [ite_eq_right (Ne.symm no)] at f
  omega

theorem alternatives (k : Conserved G R w) (p : FourOn G R c) (u : Patch G R P w)
    (h : EndAt G R P x) (j : EndAt G R P y) (ne : x ≠ y) (nx : w x ≠ 0)
    (i : r ∈ P) (e : G.Adj x r) :
    (c x = c y ∧ w x = -w y) ∨ (c r = c y ∧ w x = w y) := by
  obtain ⟨d,q,t,l⟩ := relay k p u h j ne nx i e
  have b := p.valid _ h.mem _ (u.sub i) e
  have eq (a) (ha : a < 4) :
      (if c x = a then w x else 0) + (if c y = a then w y else 0) =
      (if c r = a then w x else 0) + (if d y = a then w y else 0) := by
    have z := k.local_sum p q (insert_subset h.mem (singleton_subset_iff.mpr j.mem))
      (fun v _ m n => by
        simp only [mem_insert,mem_singleton,not_or] at m
        exact (l v (fun a => n (u.zero v a)) m.1 m.2).symm) ha
    simpa only [sum_insert (show x ∉ ({y} : Finset V) by simp [ne]),sum_singleton,t] using z
  exact two_changes nx (p.bound _ h.mem) (p.bound _ (u.sub i)) b eq

theorem separate_ends (k : Conserved G R w) (p : FourOn G R c) (u : Patch G R P w)
    (h : EndAt G R P x) (j : EndAt G R P y) (nx : w x ≠ 0) : ¬G.Adj x y := by
  intro edge
  obtain ⟨r,i,e⟩ := h.touch
  have a := (alternatives k p u h j edge.ne nx i e).resolve_left
    (fun l => p.valid _ h.mem _ j.mem edge l.1)
  exact j.out (((k.rainbow p h.mem nx h.small).2
    (mem_anchors.mpr ⟨u.sub i,e⟩) (mem_anchors.mpr ⟨j.mem,edge⟩) a.1) ▸ i)

omit [DecidableEq V] in
theorem incompatible {A B C I J : ℕ} (nx : w x ≠ 0) (t : A ≠ I) (v : B ≠ J)
    (a : (A = B ∧ w x = -w y) ∨ (I = B ∧ w x = w y))
    (b : (A = C ∧ w x = -w z) ∨ (I = C ∧ w x = w z))
    (g : (B = C ∧ w y = -w z) ∨ (J = C ∧ w y = w z)) : False := by
  rcases a with a|a <;> rcases b with b|b <;> rcases g with g|g <;> grind

theorem no_third (k : Conserved G R w) (p : FourOn G R c) (u : Patch G R P w)
    (h : EndAt G R P x) (j : EndAt G R P y) (l : EndAt G R P z)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (nx : w x ≠ 0) : False := by
  obtain ⟨r,i,e⟩ := h.touch
  obtain ⟨s,m,f⟩ := j.touch
  have a := alternatives k p u h j xy nx i e
  have b := alternatives k p u h l xz nx i e
  have ny : w y ≠ 0 := by rcases a with a|a <;> omega
  have g := alternatives k p u j l yz ny m f
  have t := p.valid _ h.mem _ (u.sub i) e
  have v := p.valid _ j.mem _ (u.sub m) f
  exact incompatible nx t v a b g

/-- Even ends of weight zero count against the bound. One nonzero
end forces the same absolute weight at every other end. -/
theorem at_most_two (k : Conserved G R w) (p : FourOn G R c) (u : Patch G R P w)
    (h : EndAt G R P x) (nx : w x ≠ 0) :
    (R.filter (EndAt G R P)).card ≤ 2 := by
  let A := R.filter (EndAt G R P)
  have m : x ∈ A := mem_filter.mpr ⟨h.mem,h⟩
  have small : (A.erase x).card ≤ 1 := by
    apply card_le_one.mpr
    intro y a z b
    obtain ⟨yx,j⟩ := mem_erase.mp a
    obtain ⟨zx,l⟩ := mem_erase.mp b
    exact by_contra fun n => no_third k p u h (mem_filter.mp j).2 (mem_filter.mp l).2
      yx.symm zx.symm n nx
  rw [card_erase_of_mem m] at small
  change A.card ≤ 2
  omega

end ThreeEdges.Boundary
