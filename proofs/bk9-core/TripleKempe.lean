import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.FinCases

/-! A necessary condition on every coloring with one rainbow triple.
The three paths use disjoint sets of constraint rows. -/
namespace TripleKempe
open Relation
abbrev C := Fin 3
variable {G R : Type*}

/-- Each row r picks the specified port from each of three groups. -/
structure System (G R : Type*) where
  group : R → C → G
  port : R → C → C
  distinct : ∀ r, Function.Injective (group r)

abbrev Coloring (G : Type*) := G → Equiv.Perm C

variable (S : System G R) (f : Coloring G)
def read (r : R) (i : C) := f (S.group r i) (S.port r i)
def Good (r : R) := ¬ Function.Injective (read S f r)

/-- When color z stays fixed, only the agreeing pair of a row with a
singleton z can impose a link. Label the link by its row. -/
def Link (r : R) (z : C) (u v : G) : Prop :=
  ∃ i j k, i ≠ j ∧ S.group r i = u ∧ S.group r j = v ∧
    read S f r i = read S f r j ∧ read S f r i ≠ z ∧ read S f r k = z

def Step (z : C) (u v : G) := ∃ r, Link S f r z u v

theorem symm {z : C} {u v : G} (h : Step S f z u v) : Step S f z v u := by
  obtain ⟨r,i,j,k,ne,hu,hv,eq,nz,hk⟩ := h
  exact ⟨r,j,i,k,ne.symm,hv,hu,eq.symm,eq.symm ▸ nz,hk⟩

theorem avoids_defect {r : R} {z : C} {u v : G} (h : Link S f r z u v) :
    Good S f r := by
  obtain ⟨i,j,_,ne,_,_,eq,_⟩ := h
  exact fun inj => ne (inj eq)

private theorem three (i j k l : C) (a : i ≠ j) (b : i ≠ k) (c : j ≠ k) :
    l = i ∨ l = j ∨ l = k := by
  revert i j k l
  decide

/-- Each row can occur in at most one of the three link graphs. -/
theorem unique_label {r : R} {z w : C} {u v x y : G}
    (h : Link S f r z u v) (h' : Link S f r w x y) : z = w := by
  obtain ⟨i,j,k,ne,_,_,eq,nz,hk⟩ := h
  obtain ⟨a,b,d,ab,_,_,same,nw,hd⟩ := h'
  have ik : i ≠ k := by rintro rfl; contradiction
  have jk : j ≠ k := by rintro rfl; exact nz (eq.trans hk)
  have dich (l : C) : read S f r l = read S f r i ∨ l = k := by
    rcases three i j k l ne ik jk with rfl|rfl|rfl
    · exact Or.inl rfl
    · exact Or.inl eq.symm
    · exact Or.inr rfl
  rcases dich d with q|rfl
  · have ak := (dich a).resolve_left (fun e => nw (e.trans (q.symm.trans hd)))
    have bk := (dich b).resolve_left (fun e => nw (same.trans (e.trans (q.symm.trans hd))))
    exact (ab (ak.trans bk.symm)).elim
  · exact hk.symm.trans hd

noncomputable def change (z a b : C) (root u : G) : Equiv.Perm C := by
  classical
  exact if ReflTransGen (Step S f z) root u then (f u).trans (Equiv.swap a b) else f u

/-- Exchanging two colors throughout a component preserves all good rows. -/
theorem preserves {z a b : C} (za : z ≠ a) (zb : z ≠ b)
    (root : G) {r : R} (ok : Good S f r) : Good S (change S f z a b root) r := by
  classical
  intro bad
  have swapZ : Equiv.swap a b z = z := Equiv.swap_apply_of_ne_of_ne za zb
  have atZ (i : C) : read S (change S f z a b root) r i = z ↔ read S f r i = z := by
    unfold read change
    split
    · rw [Equiv.trans_apply]
      exact ⟨fun h => (Equiv.swap a b).injective (h.trans swapZ.symm),
        fun h => by rw [h,swapZ]⟩
    · rfl
  obtain ⟨k,hk⟩ := Finite.surjective_of_injective bad z
  unfold Good Function.Injective at ok
  push Not at ok
  obtain ⟨i,j,h,ne⟩ := ok
  have nz : read S f r i ≠ z := by
    intro hz
    exact ne (bad (((atZ i).mpr hz).trans ((atZ j).mpr (h.symm.trans hz)).symm))
  have edge : Step S f z (S.group r i) (S.group r j) :=
    ⟨r,i,j,k,ne,rfl,rfl,h,nz,(atZ k).mp hk⟩
  have reach : ReflTransGen (Step S f z) root (S.group r i) ↔
      ReflTransGen (Step S f z) root (S.group r j) :=
    ⟨fun u => u.tail edge,fun u => u.tail (symm S f edge)⟩
  apply ne
  apply bad
  unfold read change
  rw [if_congr reach rfl rfl]
  split
  · exact congrArg (Equiv.swap a b) h
  · exact h

/-- Apply for the three choices of the fixed color z. -/
theorem forced_path (uncolorable : ¬ ∃ g, ∀ r, Good S g r)
    {r : R} (others : ∀ s, s ≠ r → Good S f s) (rainbow : Function.Injective (read S f r))
    (i j k : C) (ik : i ≠ k) (jk : j ≠ k) :
    ReflTransGen (Step S f (read S f r k)) (S.group r i) (S.group r j) := by
  classical
  by_contra miss
  apply uncolorable
  refine ⟨change S f (read S f r k) (read S f r i) (read S f r j) (S.group r i), ?_⟩
  intro s
  by_cases h : s = r
  · subst s
    intro inj
    have ne : i ≠ j := by rintro rfl; exact miss .refl
    apply ne
    apply inj
    unfold read change
    unfold read at miss
    rw [ite_eq_left ReflTransGen.refl, ite_eq_right miss, Equiv.trans_apply, Equiv.swap_apply_left]
  exact preserves S f (fun e => ik (rainbow e.symm)) (fun e => jk (rainbow e.symm)) _
    (others s h)

#print axioms avoids_defect
#print axioms preserves
#print axioms unique_label
#print axioms forced_path
end TripleKempe
