import OreContact
import OreSeparation

/-! # A low vertex can escape the colour of a deleted Ore edge

Think of the edge as still present, but monochromatic. A switch is
a union of two-colour components avoiding this edge. We trace the
unique conflict down the composition and lift the switch back up.
-/
namespace ThreeEdges.Switch
open Finset SimpleGraph BK9 BK9.V3
variable {V : Type} [DecidableEq V] {G F K : SimpleGraph V}
    {S A B : Finset V} {x y v p q : V} {c : V → ℕ}

def Fault (G : SimpleGraph V) (S : Finset V) (c : V → ℕ) (a b : V) :=
  a ∈ S ∧ b ∈ S ∧ G.Adj a b ∧ c a = c b

def Unique (G : SimpleGraph V) (S : Finset V) (c : V → ℕ) :=
  ∀ a b, Fault G S c a b → ∀ i j, Fault G S c i j → i = a ∨ i = b

def Free (G : SimpleGraph V) (S : Finset V) (c : V → ℕ) (v : V) :=
  ∀ b ∈ S, G.Adj v b → c v ≠ c b

def Lit (c : V → ℕ) (v : V) (i : ℕ) (a : V) := c a = c v ∨ c a = i

def Can (G : SimpleGraph V) (S : Finset V) (c : V → ℕ) (v : V) :=
  ∃ i < 4, i ≠ c v ∧ ∃ M : V → Prop, M v ∧
    ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → Lit c v i a → Lit c v i b →
      (M a ↔ M b) ∧ (c a = c b → ¬ M a)

omit [DecidableEq V] in
theorem Fault.flip (h : Fault G S c p q) : Fault G S c q p :=
  ⟨h.2.1,h.1,h.2.2.1.symm,h.2.2.2.symm⟩

theorem exists_fault (o : FiveOreOn G S) (bd : ∀ a ∈ S, c a < 4) :
    ∃ a b, Fault G S c a b := by
  by_contra! no
  exact o.not_colourable ⟨c,bd,fun a ha b hb e eq => no a b ⟨ha,hb,e,eq⟩⟩

omit [DecidableEq V] in
theorem Can.separate (sw : Can G S c v) (bd : ∀ a ∈ S, c a < 4) (vs : v ∈ S)
    (bad : Fault G S c p q) (eq : c p = c v) :
    ∃ d : V → ℕ, (∀ a ∈ S, d a < 4) ∧ d p ≠ d v ∧
      ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → c a ≠ c b → d a ≠ d b := by
  classical
  obtain ⟨i,hi,ne,M,mv,ok⟩ := sw
  let f := Equiv.swap (c v) i
  let d a := if M a then f (c a) else c a
  have stay (a) (ha : ¬ Lit c v i a) : d a = c a := by
    unfold Lit at ha
    rw [not_or] at ha
    simp [d,f,Equiv.swap_apply_of_ne_of_ne ha.1 ha.2]
  have out := (ok p bad.1 q bad.2.1 bad.2.2.1 (.inl eq)
    (.inl (bad.2.2.2.symm.trans eq))).2 bad.2.2.2
  refine ⟨d,?_,by simp [d,out,mv,f,eq,ne.symm],?_⟩
  · intro a ha
    have := bd v vs
    have := bd a ha
    simp only [d,f,Equiv.swap_apply_def]
    split_ifs <;> omega
  intro a ha b hb e diff
  have cross (a b) (no : ¬ Lit c v i a) (h : c a ≠ c b) : d a ≠ d b := by
    rw [stay a no]
    unfold Lit at no
    rw [not_or] at no
    simp only [d,f,Equiv.swap_apply_def]
    split_ifs <;> tauto
  by_cases la : Lit c v i a
  · by_cases lb : Lit c v i b
    · have same := (ok a ha b hb e la lb).1
      by_cases mb : M b
      · simpa only [d,ite_eq_left mb,ite_eq_left (same.mpr mb)] using f.injective.ne diff
      simpa only [d,ite_eq_right mb,ite_eq_right (mt same.mp mb)] using diff
    exact (cross b a lb diff.symm).symm
  exact cross a b la diff

namespace Join
variable (j : OreJoin G S F A K B x y)
include j

theorem pieces {i : ℕ} {M : V → Prop} (small : i < 4) (ne : i ≠ c v) (mv : M v)
    (left : ∀ a ∈ A, ∀ b ∈ A, G.Adj a b → Lit c v i a → Lit c v i b →
      (M a ↔ M b) ∧ (c a = c b → ¬ M a))
    (right : ∀ a ∈ B, ∀ b ∈ B, G.Adj a b → Lit c v i a → Lit c v i b →
      (M a ↔ M b) ∧ (c a = c b → ¬ M a))
    (across : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b → Lit c v i a → Lit c v i b →
      (M a ↔ M b) ∧ (c a = c b → ¬ M a)) : Can G S c v := by
  refine ⟨i,small,ne,M,mv,?_⟩
  intro a ha b hb ab la lb
  rcases mem_union.mp (j.support.le ha) with aa | aa <;>
    rcases mem_union.mp (j.support.le hb) with bb | bb
  · exact left a aa b bb ab la lb
  · exact across a aa b bb ab la lb
  · obtain ⟨eq,no⟩ := across b bb a aa ab.symm lb la
    exact ⟨eq.symm,fun e m => no e.symm (eq.mpr m)⟩
  exact right a aa b bb ab la lb

theorem lift_left (va : v ∈ A) (sw : Can F A c v)
    (clean : c x ≠ c y → ∀ b ∈ B, ∀ a ∈ S, G.Adj b a → c b ≠ c a) :
    Can G S c v := by
  obtain ⟨i,small,ne,M,mv,ok⟩ := sw
  classical
  let D (a : V) := if a ∈ A then M a else c x ≠ c y ∧ (if Lit c v i x then M x else M y)
  have da (a) (ha : a ∈ A) : D a ↔ M a := by simp [D,ha]
  have db (b) (hb : b ∈ B) : D b ↔ c x ≠ c y ∧ (if Lit c v i x then M x else M y) := by
    simp [D,Finset.disjoint_left.mp j.disjoint.symm hb]
  have bs : B ⊆ S := j.support.symm ▸ subset_union_right
  refine pieces j small ne ((da _ va).mpr mv) ?_ ?_ ?_
  · intro a ha b hb e la lb
    rw [da _ ha,da _ hb]
    exact ok _ ha _ hb ((j.edge_child _ ha _ hb).mpr (.inl e)) la lb
  · intro a ha b hb e _ _
    rw [db _ ha,db _ hb]
    exact ⟨Iff.rfl,fun eq m => clean m.1 _ ha _ (bs hb) e eq⟩
  intro a ha b hb e la lb
  rw [da _ ha,db _ hb]
  have edge := (j.edge_child _ j.hx _ j.hy).mpr (Or.inr (Or.inl ⟨rfl,rfl⟩))
  have same : M a ↔ c x ≠ c y ∧ (if Lit c v i x then M x else M y) := by
    by_cases eq : c x = c y
    · have no : ¬ M a := by
        rcases j.boundary _ ha _ hb e with rfl | rfl
        · exact (ok _ j.hx _ j.hy edge la (by unfold Lit; rw [← eq]; exact la)).2 eq
        exact (ok _ j.hy _ j.hx edge.symm la (by unfold Lit; rw [eq]; exact la)).2 eq.symm
      simp [no,eq]
    rw [and_iff_right eq]
    rcases j.boundary _ ha _ hb e with rfl | rfl
    · rw [ite_eq_left la]
    by_cases lx : Lit c v i x
    · rw [ite_eq_left lx]
      exact (ok x j.hx _ j.hy edge lx la).1.symm
    rw [ite_eq_right lx]
  exact ⟨same,fun eq m => clean (same.mp m).1 _ hb _ (j.edge_sub ha) e.symm eq.symm⟩

end Join
end ThreeEdges.Switch
