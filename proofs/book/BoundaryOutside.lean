import BoundaryBlock

/-! # A conservation law on the whole exterior of a connected low set -/
namespace ThreeEdges.Boundary
open Function Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest ThreeEdges.Fours ThreeEdges.Bits
open scoped Classical
variable {V T : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D H S L : Finset V} {x y : V} {w : V → ℤ} {a : ℕ} {c d : V → ℕ} {P R : Finset V} {z r : V}


def Conserved (G : SimpleGraph V) (R : Finset V) (w : V → ℤ) :=
  ∀ c d, FourOn G R c → FourOn G R d → ∀ a : ℕ, a < 4 →
    (∑ v ∈ R, if c v = a then w v else 0) = ∑ v ∈ R, if d v = a then w v else 0

theorem failed_sum (p : Piece G R D) (b : Balanced G w D) (col : FourOn G R c)
    (bad : ¬ListCol G D (left G (R ∪ D) D (fun _ => range 4) c))
    (dis : Disjoint R D) (ha : a < 4) :
    (∑ v ∈ R, if c v = a then weight G D w v else 0) = ∑ i ∈ D, w i := by
  let f := fun v => (decide (2 ≤ c v),decide (c v % 2 = 1))
  have eq (v) (m : v ∈ R) : number (f v) = c v := by
    have h := col.bound _ m
    unfold f number
    generalize c v = k at h ⊢
    interval_cases k <;> decide
  have miss : ¬ListCol G D (traceList G R f) := by
    have t : (R ∪ D) \ D = R := by
      ext v
      simp only [mem_sdiff,mem_union]
      exact ⟨fun q => q.1.resolve_right q.2,fun m => ⟨.inl m,disjoint_left.mp dis m⟩⟩
    have same : left G (R ∪ D) D (fun _ => range 4) c = traceList G R f := by
      funext v
      unfold left traceList leftOver
      rw [t]
      exact congrArg (fun s => range 4 \ s) (image_congr fun u h => (eq u (mem_anchors.mp h).1).symm)
    rwa [← same]
  refine Eq.trans ?_ (equation p b miss a ha)
  exact sum_congr rfl fun v i => by rw [eq _ i]

theorem exterior_sum (crit : CriticalOn G S) (low : D ⊆ lo G S)
    (b : Balanced G w D) (ne : D.Nonempty) (col : FourOn G (S \ D) c) (ha : a < 4) :
    (∑ v ∈ S \ D, if c v = a then weight G D w v else 0) = ∑ i ∈ D, w i := by
  have p : Piece G (S \ D) D := by
    refine ⟨ne,b.conn,fun i h => ?_⟩
    change degIn G D i + degIn G (S \ D) i ≤ _
    rw [← degIn_union disjoint_sdiff,union_sdiff_of_subset (low.trans low_sub),
      (mem_filter.mp (low h)).2,card_range]
  apply failed_sum p b col _ disjoint_sdiff.symm ha
  rw [sdiff_union_of_subset (low.trans low_sub)]
  intro sol
  obtain ⟨g,k,t⟩ := glue (fun v h => mem_range.mpr (col.bound v h)) col.valid sol
  exact crit.bad ⟨g,fun v h => mem_range.mp (k v h),t⟩

theorem exterior (crit : CriticalOn G S) (low : D ⊆ lo G S) (ne : D.Nonempty)
    (b : Balanced G w D) : Conserved G (S \ D) (weight G D w) :=
  fun _ _ i j _ h => (exterior_sum crit low b ne i h).trans (exterior_sum crit low b ne j h).symm

omit [DecidableRel G.Adj] in
theorem Conserved.local_sum (k : Conserved G R w) (p : FourOn G R c) (q : FourOn G R d)
    (s : P ⊆ R) (fixed : ∀ v ∈ R, v ∉ P → w v ≠ 0 → c v = d v) (ha : a < 4) :
    (∑ v ∈ P, if c v = a then w v else 0) = ∑ v ∈ P, if d v = a then w v else 0 := by
  have t := k _ _ p q _ ha
  rw [← sum_sdiff s,← sum_sdiff s] at t
  have eq : (∑ v ∈ R \ P, if c v = a then w v else 0) =
      ∑ v ∈ R \ P, if d v = a then w v else 0 := by
    apply sum_congr rfl
    intro v h
    by_cases n : w v = 0
    · simp [n]
    rw [fixed v (mem_sdiff.mp h).1 (mem_sdiff.mp h).2 n]
  rw [eq] at t
  exact add_left_cancel t

omit [DecidableRel G.Adj] in
theorem repaint (p : FourOn G R c) (ha : a < 4)
    (free : ∀ v ∈ R, G.Adj x v → c v ≠ a) : FourOn G R (update c x a) := by
  constructor
  · intro v i
    by_cases e : v = x
    · subst v; simpa using ha
    rw [update_of_ne e]; exact p.bound _ i
  intro u i v j e
  by_cases h : u = x
  · subst u; rw [update_self,update_of_ne e.ne.symm]; exact (free _ j e).symm
  rw [update_of_ne h]
  by_cases l : v = x
  · subst v; rw [update_self]; exact free _ i e.symm
  rw [update_of_ne l]; exact p.valid _ i _ j e

theorem Conserved.rigid (k : Conserved G R w) (p : FourOn G R c) (i : x ∈ R)
    (nx : w x ≠ 0) : (range 4).erase (c x) ⊆ (anchors G R x).image c := by
  intro a h
  obtain ⟨n,u⟩ := mem_erase.mp h
  by_contra miss
  have q := repaint (x := x) p (mem_range.mp u) (fun v j e t =>
    miss (mem_image.mpr ⟨v,mem_anchors.mpr ⟨j,e⟩,t⟩))
  have r := k.local_sum p q (singleton_subset_iff.mpr i)
    (fun v _ m _ => (update_of_ne (mt mem_singleton.mpr m) _ _).symm) (mem_range.mp u)
  simp [n.symm] at r
  exact nx r.symm

theorem Conserved.rainbow (k : Conserved G R w) (p : FourOn G R c) (i : x ∈ R)
    (nx : w x ≠ 0) (small : degIn G R x ≤ 3) :
    degIn G R x = 3 ∧ Set.InjOn c ↑(anchors G R x) := by
  have h := card_le_card (k.rigid p i nx)
  rw [card_erase_of_mem (mem_range.mpr (p.bound _ i)),card_range] at h
  have l := card_image_le (s := anchors G R x) (f := c)
  change (anchors G R x).card ≤ 3 at small
  exact ⟨le_antisymm small (h.trans l),card_image_iff.mp (by omega)⟩

end ThreeEdges.Boundary
