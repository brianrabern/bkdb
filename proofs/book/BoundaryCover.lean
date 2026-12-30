import BoundaryEnds

/-! # Two disjoint connected sets of lows with no edges between them -/
namespace ThreeEdges.Boundary
open Function Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest ThreeEdges.Fours ThreeEdges.Bits
open scoped Classical
variable {V T : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D H S L : Finset V} {x y : V} {w : V → ℤ} {a : ℕ} {c d : V → ℕ} {P R : Finset V} {z r : V}


def Level (G : SimpleGraph V) [DecidableRel G.Adj] (R D : Finset V) (c : V → ℕ) :=
  ∀ w, Balanced G w D → ∀ a : ℕ, a < 4 →
    (∑ v ∈ R, if c v = a then weight G D w v else 0) = ∑ i ∈ D, w i

def Responsive (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) (x : V) :=
  ∃ w, Balanced G w D ∧ weight G D w x ≠ 0

structure Cover (G : SimpleGraph V) [DecidableRel G.Adj] (R D P : Finset V) : Prop where
  start : ∃ c, FourOn G R c
  either : ∀ c, FourOn G R c → Level G R D c ∨ Level G R P c

theorem Cover.rev (h : Cover G R D P) : Cover G R P D :=
  ⟨h.start,fun c p => (h.either c p).symm⟩

theorem level_of_failure (low : D ⊆ lo G S) (ne : D.Nonempty) (sub : R ⊆ S)
    (dis : Disjoint R D) (col : FourOn G R c)
    (bad : ¬ListCol G D (fun v => range 4 \ (anchors G R v).image c)) :
    Level G R D c := by
  intro w b a ha
  have p : Piece G R D := by
    refine ⟨ne,b.conn,fun i h => ?_⟩
    change degIn G D i + degIn G R i ≤ _
    rw [← degIn_union dis.symm,card_range]
    exact (degIn_mono (union_subset (low.trans low_sub) sub) i).trans
      (mem_filter.mp (low h)).2.le
  apply failed_sum p b col _ dis ha
  have t : (R ∪ D) \ D = R := by
    ext v
    simp only [mem_sdiff,mem_union]
    exact ⟨fun q => q.1.resolve_right q.2,fun m => ⟨.inl m,disjoint_left.mp dis m⟩⟩
  unfold left
  rw [t]
  exact bad

theorem cover (crit : CriticalOn G S) (l : D ⊆ lo G S) (m : P ⊆ lo G S)
    (n : D.Nonempty) (o : P.Nonempty)
    (gap : ∀ u ∈ D, ∀ v ∈ P, ¬G.Adj u v) : Cover G (S \ (D ∪ P)) D P := by
  let R := S \ (D ∪ P)
  have sub : R ⊆ S := sdiff_subset
  have a : Disjoint R D := disjoint_left.mpr fun v h i => (mem_sdiff.mp h).2 (mem_union_left _ i)
  have b : Disjoint R P := disjoint_left.mpr fun v h i => (mem_sdiff.mp h).2 (mem_union_right _ i)
  constructor
  · obtain ⟨v,i⟩ := n
    obtain ⟨c,t,q⟩ := crit.colour_proper (show R ⊂ S from
      ⟨sub,fun k => disjoint_left.mp a (k (low_sub (l i))) i⟩)
    exact ⟨c,t,q⟩
  intro c p
  let L := fun v => range 4 \ (anchors G R v).image c
  by_cases left : ListCol G D L
  · right
    refine level_of_failure m o sub b p ?_
    rintro ⟨g,k,z⟩
    obtain ⟨f,h,y⟩ := left
    have sol : ListCol G (D ∪ P) (residual G S (D ∪ P) c) := by
      refine ⟨fun v => if v ∈ D then f v else g v,fun v i => ?_,fun u i v j e => ?_⟩
      · dsimp only
        split
        next t => exact h v t
        next t => exact k v ((mem_union.mp i).resolve_left t)
      dsimp only
      split_ifs with s t t
      · exact y _ s _ t e
      · exact (gap _ s _ ((mem_union.mp j).resolve_left t) e).elim
      · exact (gap _ t _ ((mem_union.mp i).resolve_left s) e.symm).elim
      exact z _ ((mem_union.mp i).resolve_left s) _ ((mem_union.mp j).resolve_left t) e
    obtain ⟨d,r,s⟩ := glue (fun _ i => mem_range.mpr (p.bound _ i)) p.valid sol
    exact crit.bad ⟨d,fun v i => mem_range.mp (r v i),s⟩
  exact .inl (level_of_failure l n sub a p left)

theorem Level.local_sum (h : Level G R D c) (j : Level G R D d) (b : Balanced G w D)
    (s : P ⊆ R) (fixed : ∀ v, v ∉ P → d v = c v) (ha : a < 4) :
    (∑ v ∈ P, if c v = a then weight G D w v else 0) =
    ∑ v ∈ P, if d v = a then weight G D w v else 0 := by
  have t := (h w b a ha).trans (j w b a ha).symm
  rw [← sum_sdiff s,← sum_sdiff s] at t
  have eq := sum_congr (s₁ := R \ P) rfl (fun v i =>
    show (if d v = a then weight G D w v else 0) =
         (if c v = a then weight G D w v else 0) by rw [fixed v (mem_sdiff.mp i).2])
  rw [eq] at t
  exact add_left_cancel t

theorem Level.breaks (h : Level G R D c) (j : Responsive G D x) (p : FourOn G R c)
    (i : x ∈ R) (n : c x ≠ a) : ¬Level G R D (update c x a) := by
  intro v
  obtain ⟨w,b,t⟩ := j
  have q := h.local_sum v b (singleton_subset_iff.mpr i)
    (fun _ m => update_of_ne (mt mem_singleton.mpr m) _ _) (p.bound _ i)
  simp [n.symm,t] at q

theorem spare (p : FourOn G R c) (x : V) (small : degIn G R x ≤ 2) :
    ∃ a, c x ≠ a ∧ FourOn G R (update c x a) := by
  have h : ¬range 4 ⊆ insert (c x) ((anchors G R x).image c) := by
    intro sub
    have h := (card_le_card sub).trans (card_insert_le ..)
    rw [card_range] at h
    have l : ((anchors G R x).image c).card ≤ 2 := card_image_le.trans small
    omega
  obtain ⟨a,j,k⟩ := not_subset.mp h
  simp only [mem_insert,not_or] at k
  exact ⟨a,Ne.symm k.1,repaint p (mem_range.mp j) (fun v m e g =>
    k.2 (mem_image.mpr ⟨v,mem_anchors.mpr ⟨m,e⟩,g⟩))⟩

end ThreeEdges.Boundary
