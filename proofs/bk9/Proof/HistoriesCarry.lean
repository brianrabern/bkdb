import HistoriesPaths

/-! VII §4. Start with the opposite reduced colouring, carry it along
the transported H walk, and add the declarations in their original order. -/

namespace BK9.V3.Histories
open Finset BK9.V3.Partition

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q r s t p : Position V} {l k : Trace V}
  {x a u v : V} {D E : Finset V} {A : Rules G p} {B : Rules G p.flip}

theorem Geometry.forward (e : Geometry G q x a r) (m : Reverse.Minimum G)
    (miss : ∀ d ∈ D, ¬ G.Adj x d) (held : Held G q.flip E)
    (col : ColOn G ((q.B \ E) ∪ D) 4) : ColOn G ((r.B \ E) ∪ D) 4 := by
  obtain ⟨c,bd,ok⟩ := col
  have am : a ∈ (q.B \ E) ∪ D := by
    refine mem_union_left _ (mem_sdiff.mpr ⟨e.mem,fun h => ?_⟩)
    have le : 4 ≤ degIn G q.B a := held.degree _ h
    rw [e.three m] at le
    omega
  have old (u) (hu : u ∈ (r.B \ E) ∪ D) (ux : u ≠ x) : u ∈ (q.B \ E) ∪ D := by
    rw [e.recv] at hu
    rcases mem_union.mp hu with h|h
    · obtain ⟨mem,out⟩ := mem_sdiff.mp h
      exact mem_union_left _ (mem_sdiff.mpr
        ⟨(mem_insert.mp (mem_erase.mp mem).2).resolve_left ux,out⟩)
    exact mem_union_right _ h
  have colour (u) (hu : u ∈ (r.B \ E) ∪ D) (adj : G.Adj x u) : c a ≠ c u := by
    have h := (mem_union.mp hu).resolve_right (fun hit => miss _ hit adj)
    have mem := (mem_sdiff.mp h).1
    rw [e.recv] at mem
    obtain ⟨ua,ux⟩ := mem_erase.mp mem
    have ub := (mem_insert.mp ux).resolve_left adj.ne.symm
    exact ok _ am _ (old _ hu adj.ne.symm) ((e.adjacent m ub ua).mp adj.symm).symm
  refine ⟨fun y => if y = x then c a else c y,?_,?_⟩
  · intro y hy
    dsimp only
    split
    · exact bd _ am
    · exact bd _ (old _ hy (by assumption))
  intro y hy z hz adj
  by_cases yx : y = x
  · subst y
    simpa [adj.ne.symm] using colour z hz adj
  by_cases zx : z = x
  · subst z
    simpa [yx] using (colour y hy adj.symm).symm
  simpa [yx,zx] using ok _ (old _ hy yx) _ (old _ hz zx) adj

theorem History.carry (h : History A q l r D) (m : Reverse.Minimum G) (base : Tied G p q)
    (j : Walk (opposite (Wide G p.flip)) q k s) (held : Held G s.flip E)
    (col : ColOn G (s.B \ E) 4) :
    ∃ z, Walk (Wide G p) s l z ∧ Walk (opposite (Wide G p.flip)) r k z ∧
      ColOn G ((z.B \ E) ∪ D) 4 := by
  have t : Tied G p s := by simpa using (j.unflip.tied m base.flip).flip
  induction h with
  | start => exact ⟨s,.nil _,j,by simpa⟩
  | step path step ih =>
    obtain ⟨z,left,right,colour⟩ := ih
    have a := A.step (path.stage m base) step
    obtain ⟨_,u,act,next⟩ := (squares m p).strip a.step right
    exact ⟨u,left.append (.single act),next,(wide m p act).forward m a.miss
      (held.fixed m (wide m p) left) colour⟩
  | mark path mark ih =>
    obtain ⟨z,left,right,colour⟩ := ih
    have st := path.stage m base
    have good := (st.tied.stable m).toGood
    have disj := ((left.tied m t).stable m).primary.disj
    exact ⟨z,left,right,(A.mark st mark).extend m (wide m p) (wide m p.flip)
      (squares m p) good st.toHeld right disj (held.fixed m (wide m p) left) colour⟩

/-- A fixed endpoint of the rectangle. Both palettes can be obtained there
because ordered wide traces have unique targets. -/
theorem History.palette (h : History A q l r D) (m : Reverse.Minimum G) (base : Tied G p q)
    (j : History B q.flip k s E) (col : ColOn G (s.H \ E) 4)
    (path : Walk (Wide G p) s.flip l t) : ColOn G ((t.B \ E) ∪ D) 4 := by
  have walk : Walk (opposite (Wide G p.flip)) q k s.flip := by simpa using (j.walk m base.flip).flip
  have held : Held G s.flip.flip E := by simpa using (j.stage m base.flip).toHeld
  obtain ⟨z,left,_,colour⟩ := h.carry m base walk held col
  cases left.unique (fun _ _ _ _ _ a b => a.deterministic b) path
  exact colour

omit [DecidableRel G.Adj] in
theorem combine (cover : ∀ v, v ∈ D ∨ v ∈ E) (left : ColOn G D 4)
    (right : ColOn G E 4) : G.Colorable 8 := by
  obtain ⟨c,bd,ok⟩ := left
  obtain ⟨d,bd',ok'⟩ := right
  have rest (v) (out : v ∉ D) := (cover v).resolve_left out
  apply (colOn_univ_iff G 8).mp
  refine ⟨fun x => if x ∈ D then c x else d x + 4,?_,?_⟩
  · intro x _
    dsimp only
    by_cases h : x ∈ D
    · rw [ite_eq_left h]; have := bd x h; omega
    rw [ite_eq_right h]; have := bd' x (rest _ h); omega
  intro x _ y _ adj
  by_cases a : x ∈ D <;> by_cases b : y ∈ D <;> simp only [a,b,↓reduceIte]
  · exact ok _ a _ b adj
  · have := bd _ a; omega
  · have := bd _ b; omega
  exact fun eq => ok' _ (rest _ a) _ (rest _ b) adj (Nat.add_right_cancel eq)

theorem History.incompatible (h : History A q l r D) (m : Reverse.Minimum G)
    (base : Tied G p q) (j : History B q.flip k s E) (c : ColOn G (r.H \ D) 4)
    (d : ColOn G (s.H \ E) 4) : False := by
  obtain ⟨_,z,left,right⟩ := h.commute m base j
  have one := h.palette m base j d left
  have two : ColOn G ((z.H \ D) ∪ E) 4 := by
    obtain ⟨C,back⟩ : ∃ C : Rules G p.flip.flip, History C q.flip.flip l r D := by
      rw [Position.flip_flip, Position.flip_flip]
      exact ⟨A,h⟩
    exact j.palette m base.flip back c right
  have tied := right.tied m (h.stage m base).tied.flip
  apply m.not_colorable (combine _ one two)
  intro x
  rcases tied.filled x with h|h
  · by_cases hd : x ∈ D
    · exact .inl (mem_union_right _ hd)
    exact .inr (mem_union_left _ (mem_sdiff.mpr ⟨h,hd⟩))
  by_cases he : x ∈ E
  · exact .inr (mem_union_right _ he)
  exact .inl (mem_union_left _ (mem_sdiff.mpr ⟨h,he⟩))

end BK9.V3.Histories
