import Partition.Designate

/-! # A353 v2 VI §1. First reference and constrained maximum displacement -/

namespace BK9.V3.Partition
open Finset Relation

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {i x : V} {p q r : Position V} {S T : Finset V}

noncomputable def covered (G : SimpleGraph V) [DecidableRel G.Adj] (p : Position V)
    (S : Finset V) : Finset V := by
  classical
  exact univ.filter fun i => Selected G p i ∧ ∃ v ∈ freeRows G p i, v ∉ S

@[simp] theorem mem_covered : i ∈ covered G p S ↔
    Selected G p i ∧ ∃ v ∈ freeRows G p i, v ∉ S := by
  classical
  simp [covered]

noncomputable def coverage (G : SimpleGraph V) [DecidableRel G.Adj] (p q : Position V) : ℕ :=
  (covered G p q.B).card + (covered G p.flip q.H).card

noncomputable def displacement (G : SimpleGraph V) [DecidableRel G.Adj] (p q : Position V) : ℕ :=
  (assigned G p \ q.B).card + (assigned G p.flip \ q.H).card

structure Reference (G : SimpleGraph V) [DecidableRel G.Adj] (p : Position V) : Prop
    extends Stable G p where
  max : ∀ q, ReflTransGen (Move G) p q → coverage G p q ≤ coverage G p p

structure Best (G : SimpleGraph V) [DecidableRel G.Adj] (p q : Position V) : Prop where
  first : Reference G p
  path : ReflTransGen (Move G) p q
  left : covered G p q.B = covered G p p.B
  right : covered G p.flip q.H = covered G p.flip p.H
  max : ∀ r, ReflTransGen (Move G) p r → covered G p r.B = covered G p p.B →
    covered G p.flip r.H = covered G p.flip p.H → displacement G p r ≤ displacement G p q

theorem Stable.covered_eq (g : Stable G p) (path : ReflTransGen (Move G) p q)
    (S : Finset V) : covered G p S = covered G q S := by
  ext i
  rw [mem_covered,mem_covered,g.selected_eq path,g.free_eq path]

theorem Stable.coverage_eq (g : Stable G p) (path : ReflTransGen (Move G) p q)
    (r : Position V) : coverage G p r = coverage G q r := by
  rw [coverage,coverage,g.covered_eq path,g.flip.covered_eq (walk_flip path)]

@[simp] theorem coverage_flip (G : SimpleGraph V) [DecidableRel G.Adj] (p q : Position V) :
    coverage G p.flip q.flip = coverage G p q := by
  rw [coverage,coverage,Position.flip_flip,add_comm]
  rfl

@[simp] theorem displacement_flip (G : SimpleGraph V) [DecidableRel G.Adj] (p q : Position V) :
    displacement G p.flip q.flip = displacement G p q := by
  rw [displacement,displacement,Position.flip_flip,add_comm]
  rfl

theorem Reference.flip (h : Reference G p) : Reference G p.flip := by
  refine ⟨h.toStable.flip,?_⟩
  intro q path
  have walk : ReflTransGen (Move G) p q.flip := by simpa using walk_flip path
  have le := h.max _ walk
  rw [← coverage_flip G p q.flip,Position.flip_flip] at le
  rw [coverage_flip]
  exact le

theorem Best.flip (b : Best G p q) : Best G p.flip q.flip := by
  refine ⟨b.first.flip,walk_flip b.path,b.right,by rw [Position.flip_flip]; exact b.left,?_⟩
  intro r walk left right
  rw [Position.flip_flip] at right
  have up : ReflTransGen (Move G) p r.flip := by simpa using walk_flip walk
  have le := b.max r.flip up right left
  rw [← displacement_flip G p r.flip,Position.flip_flip] at le
  rw [displacement_flip]
  exact le

theorem Stable.reference (h : Stable G r) (m : Reverse.Minimum G) :
    ∃ p, ReflTransGen (Move G) r p ∧ Reference G p := by
  classical
  let _ := Fintype.ofFinite (Position V)
  let orbit := univ.filter (ReflTransGen (Move G) r)
  obtain ⟨p,hp,best⟩ := exists_max_image orbit (coverage G r)
    ⟨r,mem_filter.mpr ⟨mem_univ _,.refl⟩⟩
  have up := (mem_filter.mp hp).2
  refine ⟨p,up,h.reached m up,?_⟩
  intro q path
  rw [← h.coverage_eq up,← h.coverage_eq up]
  exact best q (mem_filter.mpr ⟨mem_univ _,up.trans path⟩)

theorem Reference.best (h : Reference G p) : ∃ q, Best G p q := by
  classical
  let _ := Fintype.ofFinite (Position V)
  let orbit := univ.filter fun q => ReflTransGen (Move G) p q ∧
    covered G p q.B = covered G p p.B ∧ covered G p.flip q.H = covered G p.flip p.H
  obtain ⟨q,hq,max⟩ := exists_max_image orbit (displacement G p)
    ⟨p,mem_filter.mpr ⟨mem_univ _,.refl,rfl,rfl⟩⟩
  obtain ⟨up,left,right⟩ := (mem_filter.mp hq).2
  exact ⟨q,h,up,left,right,fun _ walk a b =>
    max _ (mem_filter.mpr ⟨mem_univ _,walk,a,b⟩)⟩

theorem best_exists (m : Reverse.Minimum G) : ∃ p q, Best G p q := by
  obtain ⟨_,r,_,_,_,_,h⟩ := stable_exists m
  obtain ⟨p,_,ref⟩ := h.reference m
  exact ⟨p,ref.best⟩

theorem Best.stable (b : Best G p q) (m : Reverse.Minimum G) : Stable G q :=
  b.first.toStable.reached m b.path

theorem Best.compare (b : Best G p q) (step : Move G q r)
    (left : covered G p q.B ⊆ covered G p r.B)
    (right : covered G p.flip q.H ⊆ covered G p.flip r.H) :
    covered G p r.B = covered G p q.B ∧ covered G p.flip r.H = covered G p.flip q.H ∧
      displacement G p r ≤ displacement G p q := by
  have up := b.path.tail step
  have cap := b.first.max _ up
  unfold coverage at cap
  rw [← b.left,← b.right] at cap
  have := card_le_card left
  have := card_le_card right
  have a := (eq_of_subset_of_card_le left (by omega)).symm
  have c := (eq_of_subset_of_card_le right (by omega)).symm
  exact ⟨a,c,b.max _ up (a.trans b.left) (c.trans b.right)⟩

theorem Best.move (b : Best G p q) (step : Move G q r)
    (left : covered G p q.B ⊆ covered G p r.B)
    (right : covered G p.flip q.H ⊆ covered G p.flip r.H)
    (le : displacement G p q ≤ displacement G p r) : Best G p r := by
  obtain ⟨a,c,_⟩ := b.compare step left right
  exact ⟨b.first,b.path.tail step,a.trans b.left,c.trans b.right,fun u up l s =>
    (b.max u up l s).trans le⟩

end BK9.V3.Partition
