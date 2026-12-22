import IndependentTips

/-! # A353 v2 III §2, exterior colours of a five joined to three independent tips -/

open Finset
namespace BK9.V3.Tips
open MuleLists MuleLemmas

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {F Y : Finset V} {v y : V} {c : V → ℕ}

structure Triple (G : SimpleGraph V) (F Y : Finset V) : Prop where
  core : G.IsNClique 5 F
  size : Y.card = 3
  indep : Indep G Y
  join : ∀ y ∈ Y, ∀ v ∈ F, G.Adj y v

namespace Triple

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem disj (s : Triple G F Y) : Disjoint F Y :=
  disjoint_right.mpr fun _ i j => (s.join _ i _ j).ne rfl

theorem core_cap (s : Triple G F Y) (m : ChildMinimal G) (hv : v ∈ F) :
    degIn G (univ \ (F ∪ Y)) v ≤ 2 := by
  have n := deg_compl m (F ∪ Y) v
  rw [degIn_union s.disj] at n
  have lo := clique_degIn (G := G) (C := F)
    (fun _ i _ j ne => s.core.isClique i j ne) hv
  have y := le_degIn_of_subset (G := G) (v := v) (Subset.refl Y)
    (fun y hy => (s.join y hy v hv).symm)
  rw [s.core.card_eq] at lo
  rw [s.size] at y
  omega

theorem tip_cap (s : Triple G F Y) (m : ChildMinimal G) (hy : y ∈ Y) :
    degIn G (univ \ (F ∪ Y)) y ≤ 4 := by
  have n := deg_compl m (F ∪ Y) y
  have lo := le_degIn_of_subset (G := G) (subset_union_left (s₂ := Y)) (s.join y hy)
  rw [s.core.card_eq] at lo
  omega

/-- Colour one tip with any available colour. The other two are the
independent tips of a two-tip display. -/
theorem after_one (s : Triple G F Y) (m : ChildMinimal G) (hc : Good G c (univ \ (F ∪ Y)))
    (hy : y ∈ Y) {a : ℕ} (ha : a < 8) (avoid : a ∉ seen G c (univ \ (F ∪ Y)) y) :
    ∃ B : Finset ℕ, B.card = 3 ∧ ∀ v ∈ F, insert a (seen G c (univ \ (F ∪ Y)) v) = B := by
  obtain ⟨b, w, ne, rest⟩ := card_eq_two.mp
    (show (Y.erase y).card = 2 by rw [card_erase_of_mem hy, s.size])
  have hb : b ∈ Y := (mem_erase.mp (show b ∈ Y.erase y by rw [rest]; simp)).2
  have hw : w ∈ Y := (mem_erase.mp (show w ∈ Y.erase y by rw [rest]; simp)).2
  have d : Display G F b w :=
    ⟨fun _ i _ j e => s.core.isClique i j e, by rw [s.core.card_eq]; decide,
      ne, s.indep b hb w hw, s.join b hb, s.join w hw⟩
  have yr : y ∉ (univ \ (F ∪ Y)) := by simp [hy]
  have yf : y ∉ F := disjoint_right.mp s.disj hy
  have ext : exterior F b w = insert y (univ \ (F ∪ Y)) := by
    unfold exterior
    rw [← rest]
    ext z
    simp only [mem_sdiff, mem_union, mem_univ, mem_erase, mem_insert]
    grind
  have good := extend_one hc yr ha avoid
  rw [← ext] at good
  obtain ⟨B, sz, rows⟩ := d.rows m.toCounterexample good
  rw [s.core.card_eq] at sz
  refine ⟨B, sz, fun u i => ?_⟩
  rw [← (rows u i).1, ext]
  have old (z) (h : z ∈ (univ \ (F ∪ Y))) : Function.update c y a z = c z :=
    Function.update_of_ne (fun e : z = y => yr (e ▸ h)) _ _
  ext k
  constructor
  · intro h
    rcases mem_insert.mp h with rfl | h
    · exact mem_seen.mpr ⟨y, mem_insert_self .., (s.join y hy u i).symm,
        Function.update_self ..⟩
    obtain ⟨z, hz, e, rfl⟩ := mem_seen.mp h
    exact mem_seen.mpr ⟨z, mem_insert_of_mem hz, e, old z hz⟩
  · intro h
    obtain ⟨z, hz, e, eq⟩ := mem_seen.mp h
    rcases mem_insert.mp hz with rfl | j
    · exact mem_insert.mpr (.inl (eq.symm.trans (Function.update_self ..)))
    · exact mem_insert_of_mem (mem_seen.mpr ⟨z, j, e, (old z j).symm.trans eq⟩)

/-- Each core row sees the same pair of colours A, and each tip sees A. -/
theorem common_pair (s : Triple G F Y) (m : ChildMinimal G) (hc : Good G c (univ \ (F ∪ Y))) :
    ∃ A : Finset ℕ, A.card = 2 ∧ A ⊆ range 8 ∧
      (∀ v ∈ F, seen G c (univ \ (F ∪ Y)) v = A) ∧ ∀ y ∈ Y, A ⊆ seen G c (univ \ (F ∪ Y)) y := by
  obtain ⟨y, hy⟩ := card_pos.mp (show 0 < Y.card by rw [s.size]; decide)
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < F.card by rw [s.core.card_eq]; decide)
  have cap (u : V) (i : u ∈ F) : (seen G c (univ \ (F ∪ Y)) u).card ≤ 2 :=
    (card_seen_le _ _ _).trans (s.core_cap m i)
  have t := (card_seen_le (G := G) c (univ \ (F ∪ Y)) y).trans (s.tip_cap m hy)
  obtain ⟨a, ha, avoid⟩ := exists_mem_notMem_of_card_lt_card
    (show (seen G c (univ \ (F ∪ Y)) y).card < (range 8).card by rw [card_range]; omega)
  obtain ⟨B, sz, rows⟩ := s.after_one m hc hy (mem_range.mp ha) avoid
  have common (u : V) (i : u ∈ F) : seen G c (univ \ (F ∪ Y)) u = B.erase a := by
    have h := rows u i
    have n : a ∉ seen G c (univ \ (F ∪ Y)) u := by
      intro j
      rw [insert_eq_of_mem j] at h
      have := cap u i
      rw [h, sz] at this
      contradiction
    rw [← h, erase_insert n]
  have mem : a ∈ B := by rw [← rows v hv]; simp
  have inside : B.erase a ⊆ range 8 := by
    rw [← common v hv]
    intro z hz
    obtain ⟨u, j, _, rfl⟩ := mem_seen.mp hz
    exact mem_range.mpr (hc.1 u j)
  refine ⟨_, by rw [card_erase_of_mem mem, sz], inside, common, ?_⟩
  intro w hw z hz
  by_contra miss
  obtain ⟨C, n, h⟩ := s.after_one m hc hw (mem_range.mp (inside hz)) miss
  have zmem : z ∈ seen G c (univ \ (F ∪ Y)) v := by rw [common v hv]; exact hz
  have eq := h v hv
  rw [insert_eq_of_mem zmem] at eq
  have := cap v hv
  rw [eq, n] at this
  contradiction

/-- If a colour is available at every tip, use it on all three. This would
leave five colours free on every core row and complete the colouring. -/
theorem cover (s : Triple G F Y) (m : ChildMinimal G) (hc : Good G c (univ \ (F ∪ Y)))
    {A : Finset ℕ} (size : A.card = 2) (rows : ∀ v ∈ F, seen G c (univ \ (F ∪ Y)) v = A) :
    range 8 ⊆ Y.biUnion (seen G c (univ \ (F ∪ Y))) := by
  intro a ha
  by_contra miss
  have avoid (y : V) (hy : y ∈ Y) : a ∉ seen G c (univ \ (F ∪ Y)) y :=
    fun h => miss (mem_biUnion.mpr ⟨y, hy, h⟩)
  let g := fun v => if v ∈ Y then a else c v
  have out (v) (i : v ∈ univ \ F) (j : v ∉ Y) : v ∈ (univ \ (F ∪ Y)) := by
    simp only [mem_sdiff, mem_union] at i ⊢
    tauto
  have good : Good G g (univ \ F) := by
    constructor
    · intro v i
      by_cases j : v ∈ Y
      · simpa [g, j] using mem_range.mp ha
      · simpa [g, j] using hc.1 v (out v i j)
    · intro u i v j e
      by_cases k : u ∈ Y <;> by_cases l : v ∈ Y <;> simp only [g, k, l, ite_true, ite_false]
      · exact (s.indep _ k _ l e).elim
      · exact fun eq => avoid u k (mem_seen.mpr ⟨v, out v j l, e, eq.symm⟩)
      · exact fun eq => avoid v l (mem_seen.mpr ⟨u, out u i k, e.symm, eq⟩)
      · exact hc.2 _ (out u i k) _ (out v j l) e
  have incl (v) (hv : v ∈ F) : seen G g (univ \ F) v ⊆ insert a A := by
    intro d hd
    obtain ⟨u, hu, e, rfl⟩ := mem_seen.mp hd
    by_cases j : u ∈ Y
    · simp [g, j]
    rw [show g u = c u from ite_eq_right j, ← rows v hv]
    exact mem_insert_of_mem (mem_seen.mpr ⟨u, out u hu j, e, rfl⟩)
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < F.card by rw [s.core.card_eq]; decide)
  rcases extend_clique good (C := F) sdiff_disjoint.symm (insert a A)
      (by have := card_insert_le a A; rw [s.core.card_eq]; omega)
      (fun u i => by rw [sdiff_eq_empty_iff_subset.mpr (incl _ i), card_empty]; decide)
      with ⟨g', _, good'⟩ | ⟨d, outside, all⟩
  · rw [sdiff_union_of_subset (subset_univ _)] at good'
    exact no_good m good'
  · exact outside (incl _ hv (all v hv))

end Triple
end BK9.V3.Tips

namespace BK9.V3.Tips
open MuleLists MuleLemmas

/-- Equality in the union bound forces pairwise disjoint sets. -/
theorem disjoint_of_tight_union {ι α : Type} [DecidableEq ι] [DecidableEq α]
    {S : Finset ι} {f : ι → Finset α} (tight : ∑ i ∈ S, (f i).card ≤ (S.biUnion f).card) :
    (↑S : Set ι).PairwiseDisjoint f := by
  intro i hi j hj ne
  change i ∈ S at hi
  change j ∈ S at hj
  have bound : ((S.erase i).biUnion f).card ≤ ∑ k ∈ S.erase i, (f k).card :=
    card_biUnion_le
  have sum := sum_erase_add S (fun k => (f k).card) hi
  have eq := card_union_add_card_inter (f i) ((S.erase i).biUnion f)
  rw [← biUnion_insert, insert_erase hi] at eq
  apply Disjoint.mono_right (subset_biUnion_of_mem f (mem_erase.mpr ⟨ne.symm, hj⟩))
  exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))

namespace Triple
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {F Y : Finset V} {c : V → ℕ}

/-- The six colours outside A occur exactly once among the three tip rows.
Every tip has four exterior neighbours with distinct colours. -/
theorem palette (s : Triple G F Y) (m : ChildMinimal G) (hc : Good G c (univ \ (F ∪ Y))) :
    ∃ A : Finset ℕ, A.card = 2 ∧
      (∀ v ∈ F, seen G c (univ \ (F ∪ Y)) v = A) ∧
      (∀ y ∈ Y, (seen G c (univ \ (F ∪ Y)) y).card = 4) ∧
      (↑Y : Set V).PairwiseDisjoint (fun y => seen G c (univ \ (F ∪ Y)) y \ A) := by
  obtain ⟨A, two, inside, rows, tips⟩ := s.common_pair m hc
  let L := fun y => seen G c (univ \ (F ∪ Y)) y
  let T := fun y => L y \ A
  have bound (y : V) (i : y ∈ Y) : (T y).card ≤ 2 := by
    have l : (L y).card ≤ 4 := (card_seen_le _ _ _).trans (s.tip_cap m i)
    have eq : (T y).card + A.card = (L y).card := card_sdiff_add_card_eq_card (tips y i)
    omega
  have sub : range 8 \ A ⊆ Y.biUnion T := by
    intro d hd
    obtain ⟨i, j⟩ := mem_sdiff.mp hd
    obtain ⟨y, hy, h⟩ := mem_biUnion.mp (s.cover m hc two rows i)
    exact mem_biUnion.mpr ⟨y, hy, mem_sdiff.mpr ⟨h, j⟩⟩
  have low := card_le_card sub
  rw [card_sdiff_of_subset inside, card_range, two] at low
  have cap : ∑ y ∈ Y, (T y).card ≤ ∑ _ ∈ Y, 2 := sum_le_sum bound
  have total : (∑ _ ∈ Y, 2) = 6 := by simp [s.size]
  have ub : (Y.biUnion T).card ≤ ∑ y ∈ Y, (T y).card := card_biUnion_le
  refine ⟨A, two, rows, ?_, disjoint_of_tight_union (S := Y) (f := T) (by omega)⟩
  intro y hy
  have eq : (T y).card + A.card = (L y).card := card_sdiff_add_card_eq_card (tips y hy)
  have exactSize : (T y).card = 2 := by
    by_contra ne
    have lt : ∑ i ∈ Y, (T i).card < ∑ _ ∈ Y, 2 :=
      sum_lt_sum bound ⟨y, hy, lt_of_le_of_ne (bound _ hy) ne⟩
    omega
  change (L y).card = 4
  omega

end Triple
end BK9.V3.Tips
