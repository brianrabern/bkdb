import Hyper.Removable
import Hyper.TwoCol

/-!
# Splits into two 2-colourable sides (v3 note A-019 §1, first half)

A *split* of `E` is a hole `h` and a partition of the other vertices into two sides `A`, `B` whose
inside edges are 2-colourable.  Its cost is the number of edges inside the sides.  An optimal split
minimises the cost over all holes.

For an optimal split of a family that is not 4-colourable, with `F = inside E (A + h)`:

* `OptSplit.not_hcol_side`: `F` is not 2-colourable;
* `OptSplit.two_le_side`: the hole lies in at least two edges of `F`;
* `OptSplit.side_le`: a vertex removable in `F` lies in no more edges of `F` than the hole;
* `OptSplit.move`: such a vertex with equally many edges is the hole of another optimal split;
* `OptSplit.side_add_le`: the two sides use disjoint sets of edges at the hole.
-/

open Finset

namespace BK9.Hyper

variable {V : Type*} [DecidableEq V]

/-- A hole and two 2-colourable sides. -/
def Split (E : Finset (Finset V)) (h : V) (A B : Finset V) : Prop :=
  h ∈ verts E ∧ A ∪ B = (verts E).erase h ∧ Disjoint A B ∧
    HCol (inside E A) 2 ∧ HCol (inside E B) 2

/-- The number of edges inside the two sides. -/
def scost (E : Finset (Finset V)) (A B : Finset V) : ℕ := (inside E A).card + (inside E B).card

/-- A split of minimum cost over all holes. -/
def OptSplit (E : Finset (Finset V)) (h : V) (A B : Finset V) : Prop :=
  Split E h A B ∧ ∀ h' A' B', Split E h' A' B' → scost E A B ≤ scost E A' B'

theorem subset_verts {E : Finset (Finset V)} {e : Finset V} (he : e ∈ E) : e ⊆ verts E :=
  fun _ hv => mem_verts.mpr ⟨e, he, hv⟩

theorem hdeg_pos_iff {E : Finset (Finset V)} {v : V} : 0 < hdeg E v ↔ v ∈ verts E := by
  unfold hdeg
  rw [card_pos, mem_verts]
  constructor
  · rintro ⟨e, he⟩
    exact ⟨e, (mem_filter.mp he).1, (mem_filter.mp he).2⟩
  · rintro ⟨e, he, hv⟩
    exact ⟨e, mem_filter.mpr ⟨he, hv⟩⟩

theorem card_del_add_hdeg (E : Finset (Finset V)) (v : V) :
    (del E v).card + hdeg E v = E.card := by
  unfold del hdeg
  rw [add_comm]
  exact card_filter_add_card_filter_not (s := E) (p := fun e => v ∈ e)

omit [DecidableEq V] in
theorem WF.mono {E F : Finset (Finset V)} (h : WF E) (hF : F ⊆ E) : WF F := fun e he => h e (hF he)

section Split

variable {E : Finset (Finset V)} {h : V} {A B : Finset V}

theorem Split.symm (hs : Split E h A B) : Split E h B A :=
  ⟨hs.1, by rw [union_comm]; exact hs.2.1, hs.2.2.1.symm, hs.2.2.2.2, hs.2.2.2.1⟩

theorem scost_comm (E : Finset (Finset V)) (A B : Finset V) : scost E A B = scost E B A :=
  add_comm _ _

theorem OptSplit.symm (ho : OptSplit E h A B) : OptSplit E h B A :=
  ⟨ho.1.symm, fun h' A' B' hs => by rw [scost_comm]; exact ho.2 h' A' B' hs⟩

theorem Split.notMem_left (hs : Split E h A B) : h ∉ A := fun hA =>
  (mem_erase.mp (hs.2.1 ▸ mem_union_left B hA)).1 rfl

theorem Split.notMem_right (hs : Split E h A B) : h ∉ B := hs.symm.notMem_left

theorem Split.insert_union (hs : Split E h A B) : insert h A ∪ B = verts E := by
  rw [Finset.insert_union, hs.2.1, insert_erase hs.1]

/-- A split shows that its hole is removable for four colours. -/
theorem Split.rem (hs : Split E h A B) : Rem E 4 h := by
  refine hcol_add (a := 2) (b := 2) (X := A) (Y := B) (hs.2.2.2.1.mono ?_) (hs.2.2.2.2.mono ?_)
    ?_ hs.2.2.1 (by norm_num)
  · exact fun e he => mem_inside.mpr ⟨(mem_del.mp (mem_inside.mp he).1).1, (mem_inside.mp he).2⟩
  · exact fun e he => mem_inside.mpr ⟨(mem_del.mp (mem_inside.mp he).1).1, (mem_inside.mp he).2⟩
  · intro e he x hx
    rw [hs.2.1]
    obtain ⟨heE, hhe⟩ := mem_del.mp he
    exact mem_erase.mpr ⟨fun hxh => hhe (hxh ▸ hx), subset_verts heE hx⟩

/-- If `E` is not 4-colourable, the side `A` together with the hole is not 2-colourable. -/
theorem Split.not_hcol_side (hE : ¬ HCol E 4) (hs : Split E h A B) :
    ¬ HCol (inside E (insert h A)) 2 := by
  intro hc
  refine hE (hcol_add (a := 2) (b := 2) hc hs.2.2.2.2 ?_ ?_ (by norm_num))
  · intro e he
    rw [hs.insert_union]
    exact subset_verts he
  · rw [disjoint_insert_left]
    exact ⟨hs.notMem_right, hs.2.2.1⟩

theorem Split.rem_side (hs : Split E h A B) : Rem (inside E (insert h A)) 2 h := by
  unfold Rem
  rw [del_inside, erase_insert hs.notMem_left]
  exact hs.2.2.2.1

/-- The hole lies in at least two edges inside `A + h`. -/
theorem Split.two_le_side (hwf : WF E) (hE : ¬ HCol E 4) (hs : Split E h A B) :
    2 ≤ hdeg (inside E (insert h A)) h :=
  le_hdeg_of_rem (hwf.mono (inside_subset _ _)) (hs.not_hcol_side hE) hs.rem_side

/-- The two sides use different edges at the hole. -/
theorem Split.side_add_le (hwf : WF E) (hs : Split E h A B) :
    hdeg (inside E (insert h A)) h + hdeg (inside E (insert h B)) h ≤ hdeg E h := by
  unfold hdeg
  rw [← card_union_of_disjoint]
  · refine card_le_card ?_
    intro e he
    rcases mem_union.mp he with h1 | h1
    · exact mem_filter.mpr ⟨(mem_inside.mp (mem_filter.mp h1).1).1, (mem_filter.mp h1).2⟩
    · exact mem_filter.mpr ⟨(mem_inside.mp (mem_filter.mp h1).1).1, (mem_filter.mp h1).2⟩
  · rw [disjoint_left]
    intro e h1 h2
    have hA := (mem_inside.mp (mem_filter.mp h1).1).2
    have hB := (mem_inside.mp (mem_filter.mp h2).1).2
    have heE := (mem_inside.mp (mem_filter.mp h1).1).1
    have hsub : e ⊆ {h} := by
      intro x hx
      rw [mem_singleton]
      by_contra hne
      exact disjoint_left.mp hs.2.2.1 ((mem_insert.mp (hA hx)).resolve_left hne)
        ((mem_insert.mp (hB hx)).resolve_left hne)
    have := card_le_card hsub
    have := hwf e heE
    simp at *
    omega

/-- Moving the hole inside `A + h`. -/
theorem Split.move (hE : ¬ HCol E 4) (hwf : WF E) (hs : Split E h A B) {u : V}
    (hu : Rem (inside E (insert h A)) 2 u) :
    u ∈ insert h A ∧ Split E u ((insert h A).erase u) B := by
  have hpos : 0 < hdeg (inside E (insert h A)) u :=
    lt_of_lt_of_le (by norm_num)
      (le_hdeg_of_rem (hwf.mono (inside_subset _ _)) (hs.not_hcol_side hE) hu)
  obtain ⟨e, he, hue⟩ := mem_verts.mp (hdeg_pos_iff.mp hpos)
  have huJ : u ∈ insert h A := (mem_inside.mp he).2 hue
  have huB : u ∉ B := by
    intro hB
    rcases mem_insert.mp huJ with rfl | hA
    · exact hs.notMem_right hB
    · exact disjoint_left.mp hs.2.2.1 hA hB
  refine ⟨huJ, ?_, ?_, ?_, ?_, hs.2.2.2.2⟩
  · rw [← hs.insert_union]
    exact mem_union_left _ huJ
  · rw [← hs.insert_union, erase_union_distrib, erase_eq_of_notMem huB]
  · rw [disjoint_left]
    intro x hx hxB
    rcases mem_insert.mp (mem_erase.mp hx).2 with rfl | hxA
    · exact hs.notMem_right hxB
    · exact disjoint_left.mp hs.2.2.1 hxA hxB
  · rw [← del_inside]
    exact hu

theorem scost_move (hs : Split E h A B) (u : V) :
    scost E ((insert h A).erase u) B + hdeg (inside E (insert h A)) u
      = scost E A B + hdeg (inside E (insert h A)) h := by
  have h1 := card_del_add_hdeg (inside E (insert h A)) u
  have h2 := card_del_add_hdeg (inside E (insert h A)) h
  rw [del_inside] at h1 h2
  rw [erase_insert hs.notMem_left] at h2
  unfold scost
  omega

end Split

section OptSplit

variable {E : Finset (Finset V)} {h : V} {A B : Finset V}

/-- At an optimal split, a vertex removable in `A + h` lies in no more edges inside `A + h` than
the hole. -/
theorem OptSplit.side_le (hE : ¬ HCol E 4) (hwf : WF E) (ho : OptSplit E h A B) {u : V}
    (hu : Rem (inside E (insert h A)) 2 u) :
    hdeg (inside E (insert h A)) u ≤ hdeg (inside E (insert h A)) h := by
  have h1 := ho.2 _ _ _ (ho.1.move hE hwf hu).2
  have h2 := scost_move ho.1 u
  omega

/-- If it lies in equally many, it is the hole of an optimal split with the same other side. -/
theorem OptSplit.move (hE : ¬ HCol E 4) (hwf : WF E) (ho : OptSplit E h A B) {u : V}
    (hu : Rem (inside E (insert h A)) 2 u)
    (heq : hdeg (inside E (insert h A)) u = hdeg (inside E (insert h A)) h) :
    OptSplit E u ((insert h A).erase u) B := by
  refine ⟨(ho.1.move hE hwf hu).2, fun h' A' B' hs' => ?_⟩
  have h1 := ho.2 h' A' B' hs'
  have h2 := scost_move ho.1 u
  omega

/-- Optimal splits exist as soon as some vertex is removable for four colours. -/
theorem exists_optSplit (hwf : WF E) (hE : ¬ HCol E 4) {v : V} (hv : Rem E 4 v) :
    ∃ h A B, OptSplit E h A B := by
  classical
  have hvV : v ∈ verts E :=
    hdeg_pos_iff.mp (lt_of_lt_of_le (by norm_num) (le_hdeg_of_rem hwf hE hv))
  obtain ⟨X, Y, hXY, hdis, hX, hY⟩ :=
    hcol_split (a := 2) (b := 2) (by norm_num) (by norm_num) hv ((verts E).erase v)
  have hsub : ∀ Z : Finset V, Z ⊆ (verts E).erase v → inside E Z ⊆ inside (del E v) Z := by
    intro Z hZ e he
    obtain ⟨heE, heZ⟩ := mem_inside.mp he
    exact mem_inside.mpr ⟨mem_del.mpr ⟨heE, fun hve => (mem_erase.mp (hZ (heZ hve))).1 rfl⟩, heZ⟩
  have hs : Split E v X Y := ⟨hvV, hXY, hdis,
    hX.mono (hsub X (hXY ▸ subset_union_left)), hY.mono (hsub Y (hXY ▸ subset_union_right))⟩
  let s : Finset (V × Finset V × Finset V) :=
    ((verts E) ×ˢ ((verts E).powerset ×ˢ (verts E).powerset)).filter
      fun t => Split E t.1 t.2.1 t.2.2
  have hmem : ∀ h' A' B', Split E h' A' B' → (h', A', B') ∈ s := by
    intro h' A' B' hs'
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hs'.1, mem_product.mpr ⟨?_, ?_⟩⟩, hs'⟩
    · exact mem_powerset.mpr fun x hx =>
        (mem_erase.mp (hs'.2.1 ▸ mem_union_left _ hx)).2
    · exact mem_powerset.mpr fun x hx =>
        (mem_erase.mp (hs'.2.1 ▸ mem_union_right _ hx)).2
  obtain ⟨t, ht, hmin⟩ := exists_min_image s (fun t => scost E t.2.1 t.2.2)
    ⟨(v, X, Y), hmem v X Y hs⟩
  exact ⟨t.1, t.2.1, t.2.2, (mem_filter.mp ht).2,
    fun h' A' B' hs' => hmin (h', A', B') (hmem h' A' B' hs')⟩

end OptSplit

end BK9.Hyper
