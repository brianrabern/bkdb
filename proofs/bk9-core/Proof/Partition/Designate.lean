import Partition.Index

/-! # A353 v2 VI §1. The reference occupants and extra designations -/

namespace BK9.V3.Partition
open Finset Relation

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {i j x y t : V} {p q : Position V} {Q : Finset V}

/-- F at a six-support index, and the empty set at all other indices. -/
noncomputable def freeRows (G : SimpleGraph V) [DecidableRel G.Adj] (p : Position V) (i : V) :
    Finset V := by
  classical
  exact (actual G p i).filter fun t =>
    (actual G p i).card = 6 ∧ (∀ j, t ∉ actual G p.flip j) ∧
    ∀ Q, G.IsNClique 5 Q → t ∈ Q → 2 ≤ (Q ∩ actual G p i).card

@[simp] theorem mem_freeRows :
    x ∈ freeRows G p i ↔ x ∈ actual G p i ∧ (actual G p i).card = 6 ∧
      (∀ j, x ∉ actual G p.flip j) ∧
      ∀ Q, G.IsNClique 5 Q → x ∈ Q → 2 ≤ (Q ∩ actual G p i).card := by
  classical
  simp [freeRows]

def Selected (G : SimpleGraph V) [DecidableRel G.Adj] (p : Position V) (i : V) : Prop :=
  ¬ Excluded G p i ∧ 4 ≤ (freeRows G p i).card

theorem Stable.free_eq (g : Stable G p) (walk : ReflTransGen (Move G) p q) (i : V) :
    freeRows G p i = freeRows G q i := by
  ext x
  simp only [mem_freeRows,g.actual_eq walk,g.flip.actual_eq (walk_flip walk)]

theorem Stable.selected_eq (g : Stable G p) (walk : ReflTransGen (Move G) p q) :
    Selected G p i ↔ Selected G q i := by
  rw [Selected,Selected,g.excluded_eq walk,g.free_eq walk]

theorem Special.free (sp : Special G p i t) (m : Reverse.Minimum G) (g : Stable G p) :
    t ∈ freeRows G p i := by
  obtain ⟨⟨A,a,mem⟩,off⟩ := sp.data m g
  exact mem_freeRows.mpr ⟨(mem_inter.mp mem).2,a.six.card_eq,off,fun _ five hit =>
    le_trans (by decide : 2 ≤ 3) (a.intersection m mem five hit)⟩

def Exception (G : SimpleGraph V) [DecidableRel G.Adj] (p : Position V) (i t : V) : Prop :=
  t ∈ freeRows G p i \ p.B ∧ ∃ u ∈ freeRows G p i \ p.B, t ≠ u ∧
    ∃ Q, G.IsNClique 5 Q ∧ Q ∩ actual G p i = {t,u}

noncomputable def omission (G : SimpleGraph V) [DecidableRel G.Adj] (p : Position V) (i : V) :
    Finset V := by
  classical
  exact if h : ∃ t, Exception G p i t then {h.choose} else ∅

theorem omission_le (G : SimpleGraph V) [DecidableRel G.Adj] (p : Position V) (i : V) :
    (omission G p i).card ≤ 1 := by
  classical
  unfold omission
  split <;> simp

theorem omission_spec (mem : t ∈ omission G p i) : Exception G p i t := by
  classical
  unfold omission at mem
  split at mem
  · rename_i h
    rw [mem_singleton] at mem
    exact mem.symm ▸ h.choose_spec
  simp at mem

theorem Exception.not_special (e : Exception G p i t) (m : Reverse.Minimum G)
    (g : Stable G p) : ¬ Special G p i t := by
  intro sp
  obtain ⟨⟨A,a,mem⟩,_⟩ := sp.data m g
  obtain ⟨_,u,_,ne,Q,five,eq⟩ := e
  have tq := (mem_inter.mp (show t ∈ Q ∩ actual G p i by rw [eq]; simp)).1
  have n := a.intersection m mem five tq
  rw [eq,card_pair ne] at n
  omega

/-- Vertices on excluded labels have no designation tasks. At all
other labels the original four are included, along with special rows and
the selected F rows except the single possible omission. -/
def Designates (G : SimpleGraph V) [DecidableRel G.Adj] (p : Position V) (i x : V) : Prop :=
  ¬ Excluded G p i ∧ x ∈ actual G p i ∧
    (x ∈ p.B ∨ Special G p i x ∨ (Selected G p i ∧ x ∈ freeRows G p i \ omission G p i))

noncomputable def assigned (G : SimpleGraph V) [DecidableRel G.Adj] (p : Position V) :
    Finset V := by
  classical
  exact univ.filter fun x => ∃ i, Designates G p i x

@[simp] theorem mem_assigned : x ∈ assigned G p ↔ ∃ i, Designates G p i x := by
  classical
  simp [assigned]

theorem Designates.extra (d : Designates G p i x) (m : Reverse.Minimum G) (g : Stable G p)
    (off : x ∉ p.B) : x ∈ freeRows G p i ∧ x ∉ omission G p i := by
  rcases d.2.2.resolve_left off with sp | ⟨_,mem⟩
  · exact ⟨sp.free m g,fun hit => (omission_spec hit).not_special m g sp⟩
  exact mem_sdiff.mp mem

theorem Stable.disjoint_designations (g : Stable G p) (m : Reverse.Minimum G) :
    Disjoint (assigned G p) (assigned G p.flip) := by
  apply disjoint_left.mpr
  intro v left right
  obtain ⟨i,d⟩ := mem_assigned.mp left
  obtain ⟨j,e⟩ := mem_assigned.mp right
  by_cases own : v ∈ p.B
  · have off := (mem_freeRows.mp (e.extra m g.flip (disjoint_left.mp g.primary.disj own)).1).2.2.1
    exact off i (by simpa using d.2.1)
  exact (mem_freeRows.mp (d.extra m g own).1).2.2.1 j e.2.1

theorem Stable.current_label (g : Stable G p) (m : Reverse.Minimum G)
    (hit : x ∈ actual G p i) : ∃ R z, p.left i = some (R,z) := by
  obtain ⟨q,up,Q,u,lab,_⟩ := mem_actual.mp hit
  obtain ⟨R,z,mem,_⟩ := (g.terminal.fixed m g.toReady up).2.1 _ _ _ lab
  exact ⟨R,z,mem⟩

theorem Stable.off_bound (g : Stable G p) (m : Reverse.Minimum G)
    (i : V) : (actual G p i \ p.B).card ≤ 2 := by
  rcases (actual G p i).eq_empty_or_nonempty with empty | ⟨x,hx⟩
  · simp [empty]
  obtain ⟨R,z,mem⟩ := g.current_label m hx
  have lab := g.left.label _ _ _ mem
  have le := card_le_card (show R ⊆ actual G p i ∩ p.B from fun _ h =>
    mem_inter.mpr ⟨actual_in .refl mem h,lab.sub h⟩)
  have size := card_sdiff_add_card_inter (actual G p i) p.B
  have := g.terminal.actual_bound m g.toReady i
  rw [lab.four.card_eq] at le
  omega

theorem Stable.omit_pair (g : Stable G p) (m : Reverse.Minimum G)
    (xf : x ∈ freeRows G p i \ p.B) (yf : y ∈ freeRows G p i \ p.B) (diff : x ≠ y)
    (five : G.IsNClique 5 Q) (eq : Q ∩ actual G p i = {x,y}) :
    x ∈ omission G p i ∨ y ∈ omission G p i := by
  classical
  have existsOne : ∃ t, Exception G p i t := ⟨x,xf,y,yf,diff,Q,five,eq⟩
  have hit : existsOne.choose ∈ omission G p i := by simp [omission,existsOne]
  have sub : freeRows G p i \ p.B ⊆ actual G p i \ p.B :=
    sdiff_subset_sdiff (fun _ h => (mem_freeRows.mp h).1) (Subset.refl _)
  have key := eq_of_subset_of_card_le (insert_subset (sub xf) (singleton_subset_iff.mpr (sub yf)))
    (by rw [card_pair diff]; exact g.off_bound m i)
  have mem := sub existsOne.choose_spec.1
  rw [← key,mem_insert,mem_singleton] at mem
  rcases mem with same | same
  · exact Or.inl (same ▸ hit)
  exact Or.inr (same ▸ hit)

end BK9.V3.Partition
