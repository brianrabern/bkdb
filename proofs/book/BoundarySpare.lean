import BoundaryThree

/-! # At least one move to the common spare preserves extension -/
namespace ThreeEdges.Boundary
open Function Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest ThreeEdges.Fours ThreeEdges.Bits
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D S L P Q R : Finset V} {x y z : V}
local notation "Hh" => hi G S
local notation "Ll" => lo G S

variable {A B U : Finset V} {v : V} {w : V → ℤ}
    {M N : V → Finset ℕ} {a b : ℕ}

variable {T : Finset V} {c f : V → ℕ} {L : V → V → Finset ℕ} {pick : ℕ → V}

abbrev palette (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V)
    (c : V → ℕ) (v : V) := range 4 \ (anchors G R v).image c

theorem tight_lists (p : Piece G R P)
    (bad : ¬ListCol G P (palette G R c)) (i : v ∈ P) :
    (palette G R c v).card = degIn G P v ∧ Set.InjOn c ↑(anchors G R v) := by
  have sz (x) (j : x ∈ P) : degIn G P x ≤ (palette G R c x).card := by
    have l := le_card_sdiff ((anchors G R x).image c) (range 4)
    have k := card_image_le (s := anchors G R x) (f := c)
    have h := p.cap _ j
    unfold palette
    omega
  have k : (palette G R c v).card ≤ degIn G P v :=
    le_of_not_gt fun g => bad (listCol_of_surplus p.conn sz i g)
  refine ⟨le_antisymm k (sz _ i),card_image_iff.mp (le_antisymm card_image_le ?_)⟩
  have l := le_card_sdiff ((anchors G R v).image c) (range 4)
  have h := p.cap _ i
  unfold palette at k
  omega

theorem tight_at (p : Piece G R P) (_col : FourOn G R c)
    (bad : ¬ListCol G P (palette G R c)) (i : v ∈ P) :
    (palette G R c v).card = degIn G P v ∧ Set.InjOn c ↑(anchors G R v) :=
  tight_lists p bad i

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem avoid_one (three : 3 ≤ T.card) (inj : Set.InjOn c ↑T) (b : ℕ) :
    ∃ i ∈ T, c i ≠ b := by
  by_contra! n
  have h : T.image c ⊆ {b} := by
    intro x j
    obtain ⟨y,m,rfl⟩ := mem_image.mp j
    exact mem_singleton.mpr (n _ m)
  have k := card_le_card h
  rw [card_image_iff.mpr inj,card_singleton] at k
  omega

theorem quiet (n : b ≠ a) (v : V) (h : c x ≠ b ∨ v ∉ anchors G P x) (m : v ∈ P) :
    b ∈ palette G R (update c x a) v ↔ b ∈ palette G R c v := by
  have e (u) (i : u ∈ anchors G R v) : update c x a u = b ↔ c u = b := by
    by_cases d : u = x
    · subst u
      have k := h.resolve_right (fun l => l (mem_anchors.mpr ⟨m,(mem_anchors.mp i).2.symm⟩))
      simp [n.symm,k]
    rw [update_of_ne d]
  simp only [palette,mem_sdiff,mem_image]
  exact and_congr_right fun _ => not_congr (exists_congr fun u => and_congr_right (e u))

theorem spare_lists_preserve (p : Piece G R P) (col : FourOn G R c)
    (sol : ListCol G P (palette G R c)) (three : 3 ≤ T.card) (inj : Set.InjOn c ↑T)
    (two : ∀ i ∈ T, degIn G P i ≤ 2) :
    ∃ i ∈ T, ListCol G P (palette G R (update c i a)) := by
  by_contra! no
  choose pick sel skip using avoid_one three inj
  let L (i : V) := palette G R (update c i a)
  have q (b) (n : b ≠ a) (v) (m : v ∈ P) :
      b ∈ L (pick b) v ↔ b ∈ palette G R c v := quiet n v (.inl (skip b)) m
  have d (i) (_h : i ∈ T) (b) (n : b ≠ a) (v)
      (j : v ∈ deltaAt P (L i) (L (pick b)) b) : c i = b ∧ v ∈ anchors G P i := by
    obtain ⟨m,k⟩ := mem_filter.mp j
    by_contra! r
    apply k
    rw [q b n _ m]
    exact quiet n v (or_iff_not_imp_left.mpr fun l => r (not_not.mp l)) m
  have t : Trials G P T c a pick L := by
    refine ⟨three,inj,sel,fun i h =>
      ⟨fun _ m => (tight_lists p (no i h) m).1.ge,no _ h⟩,?_,?_⟩
    · exact fun i h b n => (card_le_card (fun _ j => (d i h b n _ j).2)).trans (two i h)
    intro i h b n e
    exact card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun _ j => e (d i h b n _ j).1)
  obtain ⟨f,ok,proper⟩ := sol
  apply t.impossible (decompose p.conn p.ne) proper
  intro v m
  have eq : old a pick L v = (palette G R c v).erase a := by
    ext b
    by_cases n : b = a
    · subst b; simp [old]
    simp only [old,mem_filter,mem_erase,q b n v m,palette,mem_sdiff]
    tauto
  rw [FitsOld,eq]
  split
  next e =>
    have k : Set.InjOn c ↑(anchors G R v) := by
      intro y i z j g
      let u := pick (c y)
      have l : y ≠ u := fun h => skip (c y) (congrArg c h.symm)
      have r : z ≠ u := fun h => skip (c y) ((congrArg c h.symm).trans g.symm)
      apply (tight_lists p (no u (sel _)) m).2 i j
      rwa [update_of_ne l,update_of_ne r]
    have cap := p.cap _ m
    have u := pick a
    have z := le_card_sdiff ((anchors G R v).image (update c (pick a) a)) (range 4)
    have y := card_image_le (s := anchors G R v) (f := update c (pick a) a)
    have r := (tight_lists p (no _ (sel a)) m).1
    unfold palette at r
    have sub : (anchors G R v).image c ⊆ range 4 :=
      image_subset_iff.mpr fun _ h => mem_range.mpr (col.bound _ (mem_anchors.mp h).1)
    have h : a ∈ palette G R c v := e ▸ ok v m
    rw [card_erase_of_mem h]
    have size := card_sdiff_add_card_eq_card sub
    rw [card_image_iff.mpr k] at size
    have l := card_pos.mpr ⟨_,h⟩
    unfold palette at l ⊢
    omega
  next n => exact mem_erase.mpr ⟨n,ok v m⟩

theorem spare_preserves (p : Piece G R P) (col : FourOn G R c)
    (sol : ListCol G P (palette G R c)) (three : 3 ≤ T.card) (inj : Set.InjOn c ↑T)
    (two : ∀ i ∈ T, degIn G P i ≤ 2)
    (_moves : ∀ i ∈ T, FourOn G R (update c i a)) :
    ∃ i ∈ T, ListCol G P (palette G R (update c i a)) := by
  exact spare_lists_preserve p col sol three inj two

#print axioms spare_preserves
end ThreeEdges.Boundary
