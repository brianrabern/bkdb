import PaletteCut
import LowComponents

/-! # One changed contact repairs a whole component

Minimise the uncolourable part, allowing the outside colours to vary
in lists. A low vertex of the minimum reads every one of its edges.
With that vertex erased, a change on exactly one of these edges
releases its old colour. No block decomposition is required.
-/
namespace ThreeEdges.Palette
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {E A D : Finset V} {k : ℕ} {z : V} {c : V → ℕ} {L : V → ℕ → Prop}

/-- Only the exterior has prescribed lists. -/
def Extends (G : SimpleGraph V) (k : ℕ) (E A : Finset V) (L : V → ℕ → Prop) :=
  ∃ c, Paint G (E ∪ A) k c ∧ ∀ u ∈ E, L u (c u)

/-- A set of exterior vertices whose colours can always be changed
together, without altering any other exterior colour. -/
def Turn (G : SimpleGraph V) (k : ℕ) (E : Finset V) (L : V → ℕ → Prop) (B : Finset V) :=
  B ⊆ E ∧ ∀ c, Paint G E k c → (∀ u ∈ E, L u (c u)) →
    ∃ d, Paint G E k d ∧ (∀ u ∈ E, L u (d u)) ∧ ∀ u ∈ E, (d u ≠ c u ↔ u ∈ B)

omit [DecidableRel G.Adj] in
theorem Extends.shrink (h : Extends G k E D L) (sub : A ⊆ D) :
    Extends G k E A L := by
  obtain ⟨d,p,l⟩ := h
  have t := union_subset_union (Subset.refl E) sub
  exact ⟨d,⟨fun _ u => p.1 _ (t u),fun _ u _ v => p.2 _ (t u) _ (t v)⟩,l⟩

/-- At a blocked vertex, all k colours occur on its remaining neighbours. -/
private theorem full (bad : ¬ Extends G k E A L) (out : z ∉ E) (za : z ∈ A)
    (p : Paint G (E ∪ A.erase z) k c) (l : ∀ u ∈ E, L u (c u)) :
    range k ⊆ (anchors G (E ∪ A) z).image c := by
  intro a ha
  by_contra miss
  have sub (u) (h : u ∈ E ∪ A) (ne : u ≠ z) : u ∈ E ∪ A.erase z :=
    (mem_union.mp h).elim (mem_union_left _) fun t => mem_union_right _ (mem_erase.mpr ⟨ne,t⟩)
  have free (u) (h : u ∈ E ∪ A) (e : G.Adj z u) : c u ≠ a :=
    fun eq => miss (mem_image.mpr ⟨u,mem_anchors.mpr ⟨h,e⟩,eq⟩)
  apply bad
  refine ⟨Function.update c z a,⟨?_,?_⟩,?_⟩
  · intro u h
    by_cases eq : u = z
    · subst u; simpa using mem_range.mp ha
    rw [Function.update_of_ne eq]
    exact p.1 u (sub u h eq)
  · intro u h v g e
    by_cases a' : u = z
    · subst u; simpa [e.ne.symm] using (free v g e).symm
    by_cases b : v = z
    · subst v; simpa [a'] using free u h e.symm
    simpa [a',b] using p.2 u (sub u h a') v (sub v g b) e
  · intro u h
    rw [Function.update_of_ne (show u ≠ z by rintro rfl; exact out h)]
    exact l _ h

/-- A minimum failure is a union of whole components. Every possible
turn hits that union zero or at least twice, counting edges. -/
theorem stalled (start : Extends G k E ∅ L) (bad : ¬ Extends G k E D L)
    (dis : Disjoint E D) (cap : ∀ z ∈ D, degIn G (E ∪ D) z ≤ k) :
    ∃ A ⊆ D, A.Nonempty ∧ ¬ Extends G k E A L ∧
      (∀ z ∈ A, ∀ u ∈ D, G.Adj z u → u ∈ A) ∧
      (∀ B, Turn G k E L B → (cutEdges G A B).card ≠ 1) ∧
      ∀ z ∈ A, degIn G (E ∪ D) z = k := by
  classical
  let H := D.powerset.filter fun U => ¬ Extends G k E U L
  obtain ⟨A,h,small⟩ := exists_min_image H card
    ⟨D,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,bad⟩⟩
  obtain ⟨ad,no⟩ := mem_filter.mp h
  have sub := mem_powerset.mp ad
  have minimal (z) (za : z ∈ A) : Extends G k E (A.erase z) L := by
    by_contra n
    exact (card_lt_card (erase_ssubset za)).not_ge (small _
      (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset ..).trans sub),n⟩))
  have tight (z) (za : z ∈ A) :
      anchors G (E ∪ A) z = anchors G (E ∪ D) z ∧ degIn G (E ∪ A) z = k := by
    obtain ⟨d,p,l⟩ := minimal z za
    have le := (card_le_card (full no (disjoint_right.mp dis (sub za)) za p l)).trans card_image_le
    rw [card_range] at le
    have upper := cap z (sub za)
    have eq := eq_of_subset_of_card_le
      (filter_subset_filter (G.Adj z) (union_subset_union (Subset.refl E) sub)) (upper.trans le)
    exact ⟨eq,le_antisymm ((degIn_mono (union_subset_union (Subset.refl E) sub) z).trans upper) le⟩
  refine ⟨A,sub,ne_empty_iff_nonempty.mp (fun e => no (e.symm ▸ start)),no,?_,?_,fun z h => by
    unfold degIn; rw [← (tight z h).1]; exact (tight z h).2⟩
  · intro z za u ud e
    exact (mem_union.mp (mem_anchors.mp ((tight z za).1.ge
      (mem_anchors.mpr ⟨mem_union_right _ ud,e⟩))).1).resolve_left (disjoint_right.mp dis ud)
  intro B turn one
  obtain ⟨⟨z,u⟩,only⟩ := card_eq_one.mp one
  obtain ⟨za,ub,zu⟩ := mem_cutEdges.mp (only.ge (mem_singleton_self _))
  obtain ⟨c,p,l⟩ := minimal z za
  have off := disjoint_right.mp dis (sub za)
  have pe : Paint G E k c :=
    ⟨fun _ i => p.1 _ (mem_union_left _ i),
     fun _ i _ j => p.2 _ (mem_union_left _ i) _ (mem_union_left _ j)⟩
  obtain ⟨d,q,r,diff⟩ := turn.2 c pe l
  let f := fun i => if i ∈ E then d i else c i
  have fixed (i) (hi : i ∈ A) : f i = c i := ite_eq_right (disjoint_right.mp dis (sub hi))
  have cross (i) (hi : i ∈ A.erase z) (j) (hj : j ∈ E) (e : G.Adj i j) : f i ≠ f j := by
    have out : j ∉ B := fun a => (mem_erase.mp hi).1 (congrArg Prod.fst
      (mem_singleton.mp (only.le (mem_cutEdges.mpr ⟨mem_of_mem_erase hi,a,e⟩ : (i,j) ∈ _))))
    have same : f j = c j := (ite_eq_left hj).trans (not_ne_iff.mp (mt (diff j hj).mp out))
    rw [fixed _ (mem_of_mem_erase hi),same]
    exact p.2 i (mem_union_right _ hi) j (mem_union_left _ hj) e
  have pf : Paint G (E ∪ A.erase z) k f := by
    constructor
    · intro i h
      by_cases a : i ∈ E
      · simpa [f,a] using q.1 i a
      simpa [f,a] using p.1 i h
    intro i h j g e
    rcases mem_union.mp h with a|a <;> rcases mem_union.mp g with b|b
    · simpa [f,a,b] using q.2 i a j b e
    · exact (cross j b i a e.symm).symm
    · exact cross i a j b e
    rw [fixed _ (mem_of_mem_erase a),fixed _ (mem_of_mem_erase b)]
    exact p.2 i h j g e
  have cover := full no off za p l
  have inj : Set.InjOn c ↑(anchors G (E ∪ A) z) := by
    have n := card_le_card cover
    rw [card_range,← (tight z za).2] at n
    exact card_image_iff.mp (le_antisymm card_image_le n)
  have ue := turn.1 ub
  obtain ⟨v,hv,e⟩ := mem_image.mp (full no off za pf
    (fun i h => by simpa [f,h] using r i h) (mem_range.mpr (pe.1 u ue)))
  have vu : v ≠ u := by
    rintro rfl
    exact (diff v ue).mpr ub (by simpa [f,ue] using e)
  obtain ⟨k',zv⟩ := mem_anchors.mp hv
  have same : f v = c v := by
    by_cases ve : v ∈ E
    · have out : v ∉ B := fun a => vu (congrArg Prod.snd (mem_singleton.mp
        (only.le (mem_cutEdges.mpr ⟨za,a,zv⟩ : (z,v) ∈ _))))
      exact (ite_eq_left ve).trans (not_ne_iff.mp (mt (diff v ve).mp out))
    exact fixed v ((mem_union.mp k').resolve_left ve)
  exact vu (inj hv (mem_anchors.mpr ⟨mem_union_left _ ue,zu⟩) (same.symm.trans e))

#print axioms stalled
end ThreeEdges.Palette
