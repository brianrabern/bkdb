import LinkCover

/-! # All uncertified colours occur together outside the erased set -/
namespace ThreeEdges.Boundary.Links
open Function Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest Relation
open ThreeEdges.Support BK9.V3.Partition ThreeEdges.Palette
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D S R : Finset V} {c : V → ℕ} {a : ℕ} {x : V}

omit [DecidableEq V] in
/-- Rename independently in each component to miss the same colour.
The excluded colours are fixed everywhere. -/
theorem align_missing (pc : FourOn G R c) {U : Finset ℕ} (ok : U ⊆ range 4)
    (i : a ∈ U) (miss : ∀ C, Component G R C → ∃ b ∈ U, b ∉ (anchors G C x).image c) :
    ∃ d, FourOn G R d ∧ (∀ z ∈ R, ∀ b ∉ U, c z = b ↔ d z = b) ∧
      ∀ z ∈ R, G.Adj x z → d z ≠ a := by
  choose! C comp mem using fun z (h : z ∈ R) => component_exists G h
  choose! b live off using miss
  let d z := Equiv.swap a (b (C z)) (c z)
  have e (z) (h : z ∈ R) := live (C z) (comp _ h)
  refine ⟨d,⟨fun z h => ?_,fun y m z n g => ?_⟩,fun z h j o => ?_,fun z h g => ?_⟩
  · have aa := mem_range.mp (ok i)
    have bb := mem_range.mp (ok (e z h))
    have cc := pc.bound _ h
    simp only [d,Equiv.swap_apply_def]
    split_ifs <;> assumption
  · have eq := (comp y m).unique (comp z n) ((comp y m).closed _ (mem _ m) z n g) (mem _ n)
    unfold d
    rw [eq]
    exact (Equiv.swap _ _).injective.ne (pc.valid _ m _ n g)
  · have p : a ≠ j := fun r => o (r ▸ i)
    have q : b (C z) ≠ j := fun r => o (r ▸ e z h)
    simp only [d,Equiv.swap_apply_def]
    grind
  have k : c z ≠ b (C z) := fun t => off _ (comp _ h)
    (mem_image.mpr ⟨z,mem_anchors.mpr ⟨mem _ h,g⟩,t⟩)
  exact fun n => k ((Equiv.swap a (b (C z))).injective (n.trans (Equiv.swap_apply_right _ _).symm))

/-- This definition lets us retain only the edges of selected witnesses. -/
def Blocked (G : SimpleGraph V) (S D : Finset V) (x : V) :=
  x ∉ S ∧ ¬ ColOn G (insert x S) 4 ∧ ∀ z ∈ D, ¬ G.Adj x z

/-- One exception per erased component, chosen before the candidate.
For each candidate a single remaining component supplies every other colour. -/
theorem together_blocked (col : FourOn G S c)
    (sub : D ⊆ S) (cap : ∀ z ∈ D, degIn G S z ≤ 4) :
    ∃ t : Finset V → ℕ, (∀ C, Component G D C → t C < 4) ∧
      ∀ x, Blocked G S D x → ∃ W, Component G (S \ D) W ∧
        ∀ a < 4, (∀ C, Component G D C → t C ≠ a) → a ∈ (anchors G W x).image c := by
  obtain ⟨_,_,hc,t,small,keep⟩ := certificates col sub cap
  refine ⟨t,small,?_⟩
  rintro x ⟨out,bad,o⟩
  have block (f) (h : FourOn G S f) (a) (i : a < 4)
      (free : ∀ z ∈ S \ D, G.Adj x z → f z ≠ a) : False := by
    obtain ⟨e,g,_⟩ := clash i bad (show insert x S = insert x (S ∪ ∅) by simp)
      (by simpa) (by simp) ⟨h.bound,h.valid⟩ (d := f) (by simp [Paint])
      (fun z k e => free _ (mem_sdiff.mpr ⟨k,fun w => o _ w e⟩) e) (by simp)
    exact notMem_empty _ (mem_cutEdges.mp g).2.1
  have ne : (S \ D).Nonempty := by
    by_contra! h
    exact block c col 0 (by decide) (by simp [h])
  let U := (range 4).filter fun a => ∀ C, Component G D C → t C ≠ a
  rcases U.eq_empty_or_nonempty with empty|⟨a,i⟩
  · obtain ⟨z,h⟩ := ne
    obtain ⟨W,w,_⟩ := component_exists G h
    exact ⟨W,w,fun a j k => (notMem_empty _ (empty ▸
      (show a ∈ U from mem_filter.mpr ⟨mem_range.mpr j,k⟩))).elim⟩
  by_contra! no
  have miss (W) (w : Component G (S \ D) W) : ∃ b ∈ U, b ∉ (anchors G W x).image c := by
    obtain ⟨b,j,k,n⟩ := no W w
    exact ⟨b,mem_filter.mpr ⟨mem_range.mpr j,k⟩,n⟩
  have q : FourOn G (S \ D) c :=
    ⟨hc,fun _ y _ z => col.valid _ (mem_sdiff.mp y).1 _ (mem_sdiff.mp z).1⟩
  obtain ⟨d,paint,fix,free⟩ := align_missing q (filter_subset ..) i miss
  have restore : ListCol G D (residual G S D d) := by
    apply list_components
    intro C f
    exact keep C f d paint.bound fun z j => fix z j _ fun k => (mem_filter.mp k).2 C f rfl
  obtain ⟨f,h,g⟩ := finish_piece paint restore
  exact block f h a (mem_range.mp (mem_filter.mp i).1) fun z j e => by
    rw [g _ j]; exact free z j e

variable [Fintype V] {P : Policy V} {r s : Sides V} {B : Bool} {K : Holds V}

theorem candidate.blocked (p : P.BestPaint G r K s B S)
    (i : candidate P G r K s B S D x) : Blocked G S D x := by
  obtain ⟨T,path,t,l,o⟩ := i
  obtain ⟨k,n⟩ := mem_sdiff.mp l
  refine ⟨n,fun g => ?_,o⟩
  have bound := p.best T path _ (insert_subset k t) g
  rw [card_insert_of_notMem n] at bound
  omega

theorem together_outside (p : P.BestPaint G r K s B S) (col : FourOn G S c)
    (sub : D ⊆ S) (cap : ∀ z ∈ D, degIn G S z ≤ 4) :
    ∃ t : Finset V → ℕ, (∀ C, Component G D C → t C < 4) ∧
      ∀ x, candidate P G r K s B S D x → ∃ W, Component G (S \ D) W ∧
        ∀ a < 4, (∀ C, Component G D C → t C ≠ a) → a ∈ (anchors G W x).image c := by
  obtain ⟨t,k,h⟩ := together_blocked col sub cap
  exact ⟨t,k,fun x i => h x (i.blocked p)⟩

omit [Fintype V] in
/-- For every 3+2 separation, even at different reachable positions,
the three contacts have the same three distinct colours. -/
theorem blocked_triple (col : FourOn G S c)
    (sub : D ⊆ S) (cap : ∀ z ∈ D, degIn G S z ≤ 4) (conn : ConnOn G D) (ne : D.Nonempty) :
    ∃ m < 4, ∀ x, Blocked G S D x → ∀ A ⊆ S \ D,
      (∀ y ∈ A, ∀ z ∈ (S \ D) \ A, ¬ G.Adj y z) →
      degIn G A x ≤ 3 → degIn G ((S \ D) \ A) x ≤ 2 →
      (anchors G A x).image c = (range 4).erase m := by
  obtain ⟨t,k,h⟩ := together_blocked col sub cap
  have full : Component G D D := ⟨Subset.rfl,ne,conn,fun _ _ _ i _ => i⟩
  have size : ((range 4).erase (t D)).card = 3 := by
    rw [card_erase_of_mem (mem_range.mpr (k D full)),card_range]
  refine ⟨t D,k D full,fun x hx A _ sep left right => ?_⟩
  obtain ⟨W,w,g⟩ := h x hx
  have inc : (range 4).erase (t D) ⊆ (anchors G W x).image c := by
    intro a l
    obtain ⟨n,i⟩ := mem_erase.mp l
    apply g a (mem_range.mp i)
    intro C f
    obtain ⟨y,j⟩ := f.nonempty
    rw [f.unique full j (f.sub j)]
    exact n.symm
  have three : 3 ≤ (anchors G W x).card :=
    size.ge.trans ((card_le_card inc).trans card_image_le)
  have hit : ∃ y ∈ W, y ∈ A := by
    by_contra! no
    have l := degIn_mono (G := G) (show W ⊆ (S \ D) \ A from
      fun y j => mem_sdiff.mpr ⟨w.sub j,no _ j⟩) x
    exact (by decide : ¬ 3 ≤ 2) (three.trans (l.trans right))
  obtain ⟨y,i,j⟩ := hit
  have inside (z) (path : Reach G W y z) : z ∈ A := by
    induction path with
    | refl => exact j
    | tail _ e ih => exact by_contra fun n => sep _ ih _ (mem_sdiff.mpr ⟨w.sub e.2,n⟩) e.1
  symm
  apply eq_of_subset_of_card_le _ (card_image_le.trans (left.trans size.ge))
  exact inc.trans (image_mono c fun z m => mem_anchors.mpr
    ⟨inside z (w.conn _ i _ (mem_anchors.mp m).1),(mem_anchors.mp m).2⟩)

theorem triple (p : P.BestPaint G r K s B S) (col : FourOn G S c)
    (sub : D ⊆ S) (cap : ∀ z ∈ D, degIn G S z ≤ 4) (conn : ConnOn G D) (ne : D.Nonempty) :
    ∃ m < 4, ∀ x, candidate P G r K s B S D x → ∀ A ⊆ S \ D,
      (∀ y ∈ A, ∀ z ∈ (S \ D) \ A, ¬ G.Adj y z) →
      degIn G A x ≤ 3 → degIn G ((S \ D) \ A) x ≤ 2 →
      (anchors G A x).image c = (range 4).erase m := by
  obtain ⟨m,k,h⟩ := blocked_triple col sub cap conn ne
  exact ⟨m,k,fun x i => h x (i.blocked p)⟩

#print axioms triple
#print axioms together_outside
end ThreeEdges.Boundary.Links
