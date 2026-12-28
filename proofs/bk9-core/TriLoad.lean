import TriPalette

/-! A blocked component requires a separate conservation equation
for each color on the high vertices. Contacts count with multiplicity. -/
namespace Reopen.Door.Clear.Tri.Signed
open SimpleGraph Finset Function BK9 BK9.GallaiForest
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q R U A B : Finset V} {x y z u v i j k r : V} {L : V → Finset ℕ} {w : V → ℤ}

variable {f : V → ℕ}

noncomputable def bottom (G : SimpleGraph V) [DecidableRel G.Adj] :=
  univ \ highs G

noncomputable def pieces (G : SimpleGraph V) [DecidableRel G.Adj] :=
  (bottom G).image (region G (bottom G))

noncomputable def lists (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℕ) (v : V) :=
  range 4 \ (anchors G (highs G) v).image f

def load (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (w : V → ℤ) (y : V) :=
  ∑ x ∈ U, if G.Adj x y then w x else 0

def total (H : Finset V) (a : V → ℤ) (f : V → ℕ) (c : ℕ) :=
  ∑ y ∈ H, if f y = c then a y else 0

def level (H : Finset V) (a : V → ℤ) (t : ℤ) (f : V → ℕ) :=
  ∀ c < 4, total H a f c = t

theorem splitDegree (m : U ∈ pieces G) (l : x ∈ U) :
    degIn G U x + degIn G (highs G) x = G.degree x ∧ x ∈ bottom G := by
  obtain ⟨r,mr,rfl⟩ := mem_image.mp m
  have eq := degIn_union (G := G) (disjoint_sdiff (s := highs G) (t := univ)) x
  rw [union_sdiff_of_subset (subset_univ _),degIn_univ,add_comm] at eq
  rw [regionEq mr l]
  exact ⟨eq.symm,regionSub mr l⟩

theorem available (cap : Cap G) (m : U ∈ pieces G) (l : x ∈ U) :
    degIn G U x ≤ #(lists G f x) ∧
    (#(lists G f x) ≤ degIn G U x → Set.InjOn f ↑(anchors G (highs G) x)) := by
  obtain ⟨e,a⟩ := splitDegree m l
  have n : G.degree x ≠ 5 := fun h => (mem_sdiff.mp a).2 (mem_filter.mpr ⟨mem_univ x,h⟩)
  have := cap x
  have d := le_card_sdiff ((anchors G (highs G) x).image f) (range 4)
  rw [card_range] at d
  unfold degIn at e ⊢
  unfold lists
  have k := card_image_le (s := anchors G (highs G) x) (f := f)
  exact ⟨by omega,fun h => card_image_iff.mp (by omega)⟩

theorem forced (cap : Cap G) (m : U ∈ pieces G) (p : Balanced G w U)
    (bad : ¬ListCol G U (lists G f)) :
    level (highs G) (load G U w) (∑ x ∈ U, w x) f := by
  have conn : ConnOn G U := by
    obtain ⟨_,mr,rfl⟩ := mem_image.mp m
    exact linked mr
  have sz := fun x h => (available (f := f) cap m (x := x) h).1
  intro c hc
  have eq (x) (l : x ∈ U) :
      (∑ y ∈ highs G, if f y = c then (if G.Adj x y then w x else 0) else 0) =
        w x - contribution (lists G f) w c x := by
    have inj := (available (f := f) cap m l).2 (le_of_not_gt fun t =>
      bad (listCol_of_surplus conn sz l t))
    by_cases k : c ∈ (anchors G (highs G) x).image f
    · obtain ⟨y,h,d⟩ := mem_image.mp k
      obtain ⟨my,e⟩ := mem_anchors.mp h
      have n : c ∉ lists G f x := fun a => (mem_sdiff.mp a).2 (mem_image.mpr ⟨_,h,d⟩)
      rw [sum_eq_single_of_mem y my]
      · simp [contribution,n,d,e]
      intro z mz ne
      split
      next r =>
        have no : ¬G.Adj x z := fun ez => ne (inj (mem_anchors.mpr ⟨mz,ez⟩) h (r.trans d.symm))
        simp [no]
      rfl
    have a : c ∈ lists G f x := mem_sdiff.mpr ⟨mem_range.mpr hc,k⟩
    rw [contribution,ite_eq_left a,sub_self]
    apply sum_eq_zero
    intro y my
    split
    next r =>
      have no : ¬G.Adj x y := fun e => k (mem_image.mpr ⟨y,mem_anchors.mpr ⟨my,e⟩,r⟩)
      simp [no]
    rfl
  unfold total load
  have move (y : V) : (if f y = c then (∑ x ∈ U, if G.Adj x y then w x else 0) else 0) =
      ∑ x ∈ U, if f y = c then (if G.Adj x y then w x else 0) else 0 := by
    by_cases a : f y = c <;> simp [a]
  simp_rw [move]
  rw [sum_comm,sum_congr rfl eq,sum_sub_distrib,conservation p sz bad,sub_zero]


def Paint (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℕ) :=
  (∀ v ∈ highs G, f v < 4) ∧ ∀ u ∈ highs G, ∀ v ∈ highs G, G.Adj u v → f u ≠ f v

omit [DecidableRel G.Adj] in
theorem byRegion {D : Finset V} (sol : ∀ U ∈ D.image (region G D), ListCol G U L) :
    ListCol G D L := by
  have select (U : Finset V) : ∃ g : V → ℕ, U ∈ D.image (region G D) →
      (∀ x ∈ U, g x ∈ L x) ∧
      ∀ x ∈ U, ∀ y ∈ U, G.Adj x y → g x ≠ g y := by
    by_cases l : U ∈ D.image (region G D)
    · obtain ⟨g,a,b⟩ := sol U l
      exact ⟨g,fun _ => ⟨a,b⟩⟩
    exact ⟨fun _ => 0,fun m => (l m).elim⟩
  choose g hg using select
  let R := region G D
  have atx (x) (m : x ∈ D) := hg (R x) (mem_image_of_mem _ m)
  refine ⟨fun x => g (R x) x,fun x m => (atx x m).1 _ (inRegion.mpr .refl),?_⟩
  intro x mx y my e
  have path : Reach G D x y := .tail .refl ⟨e,my⟩
  have eq : R y = R x := by
    ext a
    simp only [R,inRegion]
    exact ⟨fun p => path.trans p,fun p => (Reach.symm path mx).trans p⟩
  dsimp only
  rw [eq]
  exact (atx _ mx).2 _ (inRegion.mpr .refl) _ (inRegion.mpr path) e

theorem together (sol : ∀ U ∈ pieces G, ListCol G U (lists G f)) :
    ListCol G (bottom G) (lists G f) := byRegion sol

theorem finish (paint : Paint G f) (sol : ∀ U ∈ pieces G, ListCol G U (lists G f)) :
    G.Colorable 4 := by
  have eq : univ \ bottom G = highs G := by simp [bottom]
  apply (colOn_univ_iff G 4).mp
  suffices p : ListCol G univ (fun _ => range 4) by
    obtain ⟨g,b,h⟩ := p
    exact ⟨g,fun _ m => mem_range.mp (b _ m),h⟩
  apply glue (E := bottom G) (c := f)
  · rw [eq]; exact fun v l => mem_range.mpr (paint.1 v l)
  · rw [eq]; exact paint.2
  unfold left
  rw [eq]
  exact together sol

theorem signedColor (cap : Cap G) (paint : Paint G f)
    (breaks : ∀ U ∈ pieces G, ∃ w, Balanced G w U ∧
      ¬level (highs G) (load G U w) (∑ x ∈ U, w x) f) : G.Colorable 4 := by
  apply finish paint
  intro U m
  obtain ⟨w,p,n⟩ := breaks U m
  exact by_contra fun b => n (forced cap m p b)

end Reopen.Door.Clear.Tri.Signed
