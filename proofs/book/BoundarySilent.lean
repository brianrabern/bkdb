import BoundaryParallel

/-! # When the exterior has maximum degree two, one whole side is silent -/
namespace ThreeEdges.Boundary
open Function Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest ThreeEdges.Fours ThreeEdges.Bits
open scoped Classical
variable {V T : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D H S L : Finset V} {x y : V} {w : V → ℤ} {a : ℕ} {c d : V → ℕ} {P R : Finset V} {z r : V}


theorem Level.companion (small : ∀ x ∈ R, degIn G R x ≤ 2)
    (col : FourOn G R c) (v : Level G R D c) (few : (responsiveEnds G R D).card ≤ 2)
    (i : x ∈ responsiveEnds G R D) :
    ∃ y ∈ responsiveEnds G R D, y ≠ x ∧ c y = c x := by
  obtain ⟨⟨j,_⟩,w,b,h⟩ := mem_ends.mp i
  have miss : ¬range 4 ⊆ (responsiveEnds G R D).image c := by
    intro n
    have a := (card_le_card n).trans (card_image_le.trans few)
    rw [card_range] at a
    omega
  obtain ⟨a,l,n⟩ := not_subset.mp miss
  have hit (y) (m : y ∈ R) (u : weight G D w y ≠ 0) : y ∈ responsiveEnds G R D :=
    mem_ends.mpr ⟨⟨m,small _ m⟩,w,b,u⟩
  have t := (v w b _ (col.bound x j)).trans (v w b a (mem_range.mp l)).symm
  by_contra! no
  apply h
  have z : (∑ y ∈ R, if c y = a then weight G D w y else 0) = 0 := by
    apply sum_eq_zero
    intro y m
    split
    next e => exact by_contra fun u => n (mem_image.mpr ⟨y,hit y m u,e⟩)
    rfl
  rw [z,sum_eq_single_of_mem x j,ite_eq_left rfl] at t
  · exact t
  intro y m d
  split
  next e => exact by_contra fun u => no y (hit y m u) d e
  rfl

theorem Cover.silent (k : Cover G R D P) (small : ∀ x ∈ R, degIn G R x ≤ 2) :
    responsiveEnds G R D = ∅ ∨ responsiveEnds G R P = ∅ := by
  rcases k.dichotomy with e|e|⟨eq,t,_⟩
  · exact .inl e
  · exact .inr e
  left
  by_contra n
  obtain ⟨x,i⟩ := ne_empty_iff_nonempty.mp n
  obtain ⟨j,m⟩ := mem_ends.mp i
  have h : x ∈ responsiveEnds G R P := eq ▸ i
  obtain ⟨c,p,v⟩ := k.start_left j (mem_ends.mp h).2
  obtain ⟨a,l,q⟩ := spare p x j.2
  have g := (k.either _ q).resolve_left (v.breaks m p j.1 l)
  obtain ⟨y,u,d,r⟩ := v.companion small p t i
  rw [eq] at t u
  obtain ⟨z,f,o,s⟩ := g.companion small q t h
  rw [update_of_ne o,update_self] at s
  have b : ((responsiveEnds G R P).erase x).card ≤ 1 := by rw [card_erase_of_mem h]; omega
  have same := card_le_one.mp b _ (mem_erase.mpr ⟨d,u⟩) _ (mem_erase.mpr ⟨o,f⟩)
  exact l (r.symm.trans ((congrArg c same).trans s))

/-- One low component has zero signature at every port, even if the
other has no restriction on its block structure. -/
theorem silent_side (crit : CriticalOn G S) (l : Component G (lo G S) D)
    (m : Component G (lo G S) P) (ne : D ≠ P) (all : D ∪ P = lo G S)
    (two : ∀ x ∈ hi G S, degIn G (hi G S) x ≤ 2) :
    (∀ x ∈ hi G S, ¬Responsive G D x) ∨ (∀ x ∈ hi G S, ¬Responsive G P x) := by
  have k := component_cover crit l m ne
  rw [all] at k
  rcases k.silent two with a|a
  · left; intro x i t
    have h : x ∈ responsiveEnds G (hi G S) D := mem_ends.mpr ⟨⟨i,two x i⟩,t⟩
    exact notMem_empty x (a ▸ h)
  right; intro x i t
  have h : x ∈ responsiveEnds G (hi G S) P := mem_ends.mpr ⟨⟨i,two x i⟩,t⟩
  exact notMem_empty x (a ▸ h)

end ThreeEdges.Boundary
