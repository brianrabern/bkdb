import BoundaryPrivate

/-! # A private comparison can be last -/
namespace ThreeEdges.Boundary
open Function Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest ThreeEdges.Fours ThreeEdges.Bits
open scoped Classical
variable {V T : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {H S L : Finset V} {x y : V} {w : V → ℤ} {a : ℕ} {c : V → Colour}

variable [Fintype T] {D : T → Finset V} {B : Finset T}

noncomputable def signals (G : SimpleGraph V) [DecidableRel G.Adj] (H U : Finset V) :=
  (ports G H U).filter fun x => Detect G H U x

structure Essential (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) (D : T → Finset V)
    (c : V → Colour) (B : Finset T) : Prop where
  sub : B ⊆ active G H D c
  lose : ∀ f, ¬∀ t ∈ B, Works G H (D t) c f
  alone : ∀ t ∈ B, ∃ f, ¬Works G H (D t) c f ∧ ∀ u ∈ B, u ≠ t → Works G H (D u) c f

omit [Fintype T] in
theorem absent {U : Finset V} (h : ¬Live G H U c) (f) :
    Works G H U c f := by
  by_contra no
  exact h ⟨paint G H c f,fun _ => rfl,no⟩

theorem minimal (no : ¬∃ f, ∀ t, Works G H (D t) c f) :
    ∃ B, Essential G H D c B := by
  classical
  let A := active G H D c
  let fails (U : Finset T) := ¬∃ f, ∀ t ∈ U, Works G H (D t) c f
  have h : fails A := by
    rintro ⟨f,p⟩
    refine no ⟨f,fun t => ?_⟩
    by_cases n : Live G H (D t) c
    · exact p _ (mem_filter.mpr ⟨mem_univ _,n⟩)
    exact absent n f
  obtain ⟨B,k,m⟩ := exists_min_image (A.powerset.filter fails) card
    ⟨A,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,h⟩⟩
  obtain ⟨a,b⟩ := mem_filter.mp k
  refine ⟨B,mem_powerset.mp a,fun f p => b ⟨f,p⟩,fun t i => ?_⟩
  have ok : ¬fails (B.erase t) := fun bad => (card_erase_lt_of_mem i).not_ge
    (m _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset ..).trans (mem_powerset.mp a)),bad⟩))
  obtain ⟨f,l⟩ := of_not_not ok
  refine ⟨f,fun p => b ⟨f,fun u j => ?_⟩,fun u j n => l u (mem_erase.mpr ⟨n,j⟩)⟩
  by_cases e : u = t
  · exact e.symm ▸ p
  exact l _ (mem_erase.mpr ⟨e,j⟩)

variable (fr : Frame G H) (piece : ∀ t, Piece G H (D t))
    (one : ∀ x ∈ H, (visits G H D x).card + (waste G H D x).card ≤ 3)
    (best : Best G H D c) (ess : Essential G H D c B)
include fr piece one best ess in
theorem independent (t) (i : t ∈ B) :
    Set.InjOn (cell G H c) ↑(signals G H (D t)) := by
  intro x a y b e
  by_contra n
  obtain ⟨u,s⟩ := mem_filter.mp a
  have v := (mem_filter.mp b).1
  have hx := (mem_filter.mp u).1
  have hy := (mem_filter.mp v).1
  let X := cell G H c x
  have mx : x ∈ X := self_cell hx
  have my : y ∈ X := by unfold X; rw [e]; exact self_cell hy
  have big : 1 < X.card := one_lt_card.mpr ⟨x,mx,y,my,n⟩
  have small : X.card ≤ 2 := short fr best.1 hx
  have eq := eq_of_subset_of_card_le (show ({x,y} : Finset V) ⊆ X from
    insert_subset mx (singleton_subset_iff.mpr my)) (by rw [card_pair n]; exact small)
  obtain ⟨f,bad,rest⟩ := ess.alone t i
  let g := update f X (!f X)
  apply ess.lose g
  intro r j
  by_cases d : r = t
  · subst r; exact can_flip fr (piece t) best.1 s f bad
  refine stable (rest r j d) (fun Q q => update_of_ne ?_ _ _)
  intro same
  subst Q
  obtain ⟨z,k,l⟩ := mem_image.mp q
  have zk := (mem_filter.mp k).1
  have mz : z ∈ X := by rw [← l]; exact self_cell zk
  have a : z ∈ ({x,y} : Finset V) := eq.symm ▸ mz
  have zt : z ∈ ports G H (D t) := by
    simp only [mem_insert,mem_singleton] at a
    rcases a with rfl|rfl <;> assumption
  have limit := few fr piece one best.1 best.2 zk (by rw [l]; exact big)
  exact (not_lt.mpr limit) (one_lt_card.mpr
    ⟨r,mem_inter.mpr ⟨ess.sub j,visits_iff.mpr k⟩,
     t,mem_inter.mpr ⟨ess.sub i,visits_iff.mpr zt⟩,d⟩)

end ThreeEdges.Boundary
