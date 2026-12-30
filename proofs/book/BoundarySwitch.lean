import BoundaryContact

/-! # How to break a blocked component at a prescribed contact -/
namespace ThreeEdges.Boundary
open SimpleGraph Finset Function BK9 BK9.V3 BK9.GallaiForest ThreeEdges.Bits
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D H : Finset V} {x : V}

def swapBit (i : ℕ) := if i < 4 then if i % 2 = 0 then i+1 else i-1 else i

theorem twice : Involutive swapBit := by
  intro i
  by_cases h : i < 4
  · interval_cases i <;> decide
  simp [swapBit,h]

theorem within : ∀ i ∈ range 4, swapBit i ∈ range 4 := by decide

def bits (c : V → Colour) (s : V → Bool) (v : V) : Colour :=
  ((c v).1, (c v).2 ^^ s v)

omit [DecidableEq V] in
theorem compose (c : V → Colour) (s t : V → Bool) :
    shift swapBit (Bits.number ∘ bits c s) t = Bits.number ∘ bits c (fun v => s v ^^ t v) := by
  ext v
  simp only [shift,comp_apply,bits]
  generalize c v = p
  generalize s v = a
  generalize t v = b
  revert p a b
  decide

/-- On a fixed first-bit assignment, if a blockage is possible then
the second bit at any single contact has a fixed parity with that
of another contact in *every* blocked assignment. -/
theorem partner (t : Piece G H D) (o : Once G H D x) (c : V → Colour) :
    (∀ s, ListCol G D (traceList G H (bits c s))) ∨
    ∃ y ∈ ports G H D, y ≠ x ∧ ∃ a : Bool, ∀ s : V → Bool, (s x ^^ s y) = a →
      ListCol G D (traceList G H (bits c s)) := by
  by_cases all : ∀ s, ListCol G D (traceList G H (bits c s))
  · exact .inl all
  right
  push Not at all
  obtain ⟨s,bad⟩ := all
  let r := update s x (!s x)
  have good : ListCol G D (traceList G H (bits c r)) := by
    by_contra failure
    let a := Bits.number (bits c s x)
    have h := locked t o bad failure a a (by
      intro y n
      simp only [bits,r,update_of_ne n])
    have diff : Bits.number (bits c r x) ≠ a := by
      intro eq
      have e := congrArg Prod.snd (Bits.inj eq)
      simp [bits,r] at e
    simp [pop,← show a = Bits.number (bits c s x) from rfl,Ne.symm diff] at h
  have closed (y) : (Bits.number ∘ bits c r) y ∈ range 4 := mem_range.mpr (Bits.bound _)
  have tr (u : V → Bool) :
      shift swapBit (Bits.number ∘ bits c r) (fun v => r v ^^ u v) =
        Bits.number ∘ bits c u := by
    rw [compose]
    simp
  have sol (z) (h : ∀ b : V → Bool, b x = b z →
      ListCol G D (leftOver (range 4) (anchors G H) (shift swapBit (Bits.number ∘ bits c r) b))) :
      ∀ u : V → Bool, (u x ^^ u z) = (r x ^^ r z) →
        ListCol G D (traceList G H (bits c u)) := by
    intro u e
    have f : (r x ^^ u x) = (r z ^^ u z) := by
      revert e
      generalize u x = i
      generalize u z = j
      generalize r x = k
      generalize r z = l
      revert i j k l
      decide
    have h' := h (fun v => r v ^^ u v) f
    rw [tr] at h'
    exact h'
  rcases protect (decompose t.conn t.ne) t.ne twice within t.cap closed good with h|⟨y,z,hy,hz,n,h⟩
  · have f := h (fun v => r v ^^ s v)
    rw [tr] at f
    exact (bad f).elim
  have loc (v) (m : touches D (anchors G H) v) : v ∈ ports G H D := by
    obtain ⟨i,k,u⟩ := m
    exact mem_filter.mpr ⟨(mem_anchors.mp u).1,degIn_pos_iff.mpr ⟨i,k,(mem_anchors.mp u).2.symm⟩⟩
  by_cases eq : y = x
  · subst y
    exact ⟨z,loc _ hz,n.symm,_,sol z h⟩
  have zx : z = x := by
    by_contra ne
    have f := h (fun v => r v ^^ s v) (by simp [r,eq,ne])
    rw [tr] at f
    exact bad f
  subst z
  exact ⟨y,loc _ hy,eq,_,sol y fun b a => h b a.symm⟩

noncomputable def single (G : SimpleGraph V) [DecidableRel G.Adj] (H D : Finset V) :=
  (ports G H D).filter fun x => Once G H D x ∧ ∀ y ∈ ports G H D, ¬G.Adj x y

theorem control (t : Piece G H D) (m : x ∈ single G H D) (c : V → Colour) :
    Can (fun f => ListCol G D (traceList G H (paint G H c f))) (cell G H c x) := by
  have p := mem_filter.mp m
  rcases partner t p.2.1 c with a|⟨y,h,n,b,k⟩
  · have e := ne_empty_iff_nonempty.mpr ⟨x,self_cell (G := G) (c := c) (mem_filter.mp p.1).1⟩
    exact ⟨∅,e.symm,fun _ => ⟨false,fun f _ _ => a (fun v => f (cell G H c v))⟩⟩
  have ne : cell G H c y ≠ cell G H c x := by
    intro eq
    have v := self_cell (G := G) (c := c) (mem_filter.mp h).1
    rw [eq] at v
    exact p.2.2 y h (((mem_filter.mp v).2.1.resolve_left n).symm)
  refine ⟨_,ne,fun i => ⟨b ^^ i,fun f u v => ?_⟩⟩
  apply k (fun z => f (cell G H c z))
  simp [u,v]

end ThreeEdges.Boundary
