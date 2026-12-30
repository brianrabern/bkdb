import BoundarySignal
import BoundaryTriples

/-! # The smallest family of components that cannot be repaired

Each member can fail alone. Two ports on the same switch therefore
rule out any detectable change of the weights on that switch. -/
namespace ThreeEdges.Boundary
open Function Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest ThreeEdges.Fours ThreeEdges.Bits
open scoped Classical
variable {V T : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D H S L : Finset V} {x y : V} {w : V → ℤ} {a : ℕ} {c : V → Colour}

def Works (G : SimpleGraph V) [DecidableRel G.Adj] (H D : Finset V)
    (c : V → Colour) (f : Finset V → Bool) :=
  ListCol G D (traceList G H (paint G H c f))

def Offer (G : SimpleGraph V) [DecidableRel G.Adj] (H D : Finset V)
    (c : V → Colour) (X Y : Finset V) :=
  ∃ a : Bool, ∀ f : Finset V → Bool, (f X ^^ f Y) = a → Works G H D c f

omit [DecidableEq V] in
theorem here (i : x ∈ D) (m : y ∈ anchors G H x) : y ∈ ports G H D :=
  mem_filter.mpr ⟨(mem_anchors.mp m).1,degIn_pos_iff.mpr ⟨x,i,(mem_anchors.mp m).2.symm⟩⟩

theorem stable {f g : Finset V → Bool} (ok : Works G H D c f)
    (same : ∀ Q ∈ cells G H c D, g Q = f Q) : Works G H D c g := by
  obtain ⟨u,h,p⟩ := ok
  refine ⟨u,fun i m => ?_,p⟩
  have eq : (anchors G H i).image (number ∘ paint G H c g) =
      (anchors G H i).image (number ∘ paint G H c f) := by
    apply image_congr
    intro v k
    simp [paint,same _ (mem_image_of_mem _ (here m k))]
  simpa only [traceList,leftOver,eq] using h _ m

def Detect (G : SimpleGraph V) [DecidableRel G.Adj] (H D : Finset V) (x : V) :=
  x ∈ ports G H D ∧ (x ∈ single G H D ∨ Seen G H D x)

theorem can_flip (fr : Frame G H) (p : Piece G H D) (proper : Good G H c)
    (m : Detect G H D x) (f : Finset V → Bool) (bad : ¬Works G H D c f) :
    Works G H D c (update f (cell G H c x) (!f (cell G H c x))) := by
  let X := cell G H c x
  let g := update f X (!f X)
  have diff : g X ≠ f X := by simp [g]
  have same (Y) (n : Y ≠ X) : g Y = f Y := update_of_ne n _ _
  rcases m.2 with h|h
  · rcases partner p (once_of_single h) c with all|⟨y,i,n,b,k⟩
    · exact all (fun v => g (cell G H c v))
    have no : (f X ^^ f (cell G H c y)) ≠ b :=
      fun e => bad (k (fun v => f (cell G H c v)) e)
    apply k (fun v => g (cell G H c v))
    rw [same _ (separate_ports c h i n)]
    change (g X ^^ f (cell G H c y)) = b
    revert no diff
    generalize g X = u
    generalize f X = v
    generalize f (cell G H c y) = z
    clear k
    revert b u v z
    decide
  exact release fr p proper (mem_filter.mp m.1).1 h f g diff same bad

theorem compare_switch (fr : Frame G H) (p : Piece G H D) (proper : Good G H c)
    (m : Detect G H D x) (f : Finset V → Bool) (bad : ¬Works G H D c f) :
    ∃ Y ∈ cells G H c D, Y ≠ cell G H c x ∧ Offer G H D c (cell G H c x) Y := by
  let X := cell G H c x
  let g := update f X (!f X)
  have good : Works G H D c g := can_flip fr p proper m f bad
  have col (v) : (number ∘ paint G H c g) v ∈ range 4 := mem_range.mpr (Bits.bound _)
  let flipBy (h : Finset V → Bool) (v : V) := g (cell G H c v) ^^ h (cell G H c v)
  have eq (h) : shift swapBit (number ∘ paint G H c g) (flipBy h) = number ∘ paint G H c h := by
    rw [show paint G H c g = bits c (fun v => g (cell G H c v)) from rfl,compose]
    simp [flipBy]; rfl
  rcases protect (decompose p.conn p.ne) p.ne twice within p.cap col good with all|⟨y,z,i,j,_,r⟩
  · have h := all (flipBy f)
    rw [eq] at h
    exact (bad h).elim
  have loc (v) (l : touches D (anchors G H) v) : cell G H c v ∈ cells G H c D := by
    obtain ⟨u,a,b⟩ := l
    exact mem_image_of_mem _ (here a b)
  have n : flipBy f y ≠ flipBy f z := by
    intro e
    have h := r (flipBy f) e
    rw [eq] at h
    exact bad h
  have off (v) (l : cell G H c v ≠ X) : flipBy f v = false := by simp [flipBy,g,l]
  have pick (a b) (ha : touches D (anchors G H) b) (h : cell G H c a = X)
      (d : flipBy f a ≠ flipBy f b)
      (ok : ∀ s : V → Bool, s a = s b →
        ListCol G D (leftOver (range 4) (anchors G H) (shift swapBit (number ∘ paint G H c g) s))) :
      ∃ Y ∈ cells G H c D, Y ≠ X ∧ Offer G H D c X Y := by
    let Y := cell G H c b
    have ne : Y ≠ X := fun e => d (by simp [flipBy,h,show cell G H c b = X from e])
    refine ⟨Y,loc _ ha,ne,g X ^^ g Y,fun u l => ?_⟩
    have k : flipBy u a = flipBy u b := by
      unfold flipBy; rw [h]
      change (g X ^^ u X) = (g Y ^^ u Y)
      revert l
      generalize g X = i
      generalize g Y = j
      generalize u X = k
      generalize u Y = l
      revert i j k l
      decide
    have w := ok (flipBy u) k
    rw [eq] at w
    exact w
  by_cases e : cell G H c y = X
  · exact pick y z j e n r
  exact pick z y i (by by_contra u; exact n ((off y e).trans (off z u).symm)) n.symm
    (fun s h => r s h.symm)

end ThreeEdges.Boundary
