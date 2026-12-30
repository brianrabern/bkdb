import BoundaryTurn

/-! # Freeze the triangles already visited

A frozen vertex is safe if it has no twin or one of its twins (possibly
itself) is paired in a frozen triangle. At most one frozen vertex can be
unsafe. When there is one, continue at a twin outside the frozen set. -/
namespace ThreeEdges.Boundary
open Function Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static ThreeEdges.Bits
open scoped Classical
variable {V T : Type} [DecidableEq V] [Fintype T]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H F : Finset V}
    {D : T → Finset V} {x y z : V} {c d : V → Colour}

variable (fr : Frame G H) (piece : ∀ t, Piece G H (D t))
    (one : ∀ x ∈ H, (visits G H D x).card + (waste G H D x).card ≤ 3)
    (cap : ∀ x ∈ H, (visits G H D x).card ≤ 3)

def Risk (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V)
    (D : T → Finset V) (F : Finset V) (c : V → Colour) (y : V) : Prop :=
  y ∈ F ∧ (∃ x ∈ H, x ≠ y ∧ visits G H D x = visits G H D y) ∧
  ∀ w ∈ F, visits G H D w = visits G H D y → ¬Paired G H c w

structure Frozen (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V)
    (D : T → Finset V) (F : Finset V) (c : V → Colour) : Prop where
  opt : Best G H D c
  sub : F ⊆ H
  closed : ∀ u ∈ F, ∀ v ∈ H, G.Adj u v → v ∈ F
  full : ∀ y, Risk G H D F c y → Full G H D c y
  unique : ∀ y z, Risk G H D F c y → Risk G H D F c z → y = z

include fr piece one in
theorem nextVertex (f : Frozen G H D F c)
    (bad : ∃ x ∈ H, ∃ y ∈ H, x ≠ y ∧ visits G H D x = visits G H D y ∧ Full G H D c x) :
    ∃ x ∈ H, x ∉ F ∧ Full G H D c x ∧
      ∀ u, Risk G H D F c u → visits G H D x = visits G H D u := by
  by_cases h : ∃ y, Risk G H D F c y
  · obtain ⟨y,j⟩ := h
    obtain ⟨x,m,n,e⟩ := j.2.1
    refine ⟨x,m,?_,by unfold Full; rw [e]; exact f.full y j,fun u a => f.unique y u j a ▸ e⟩
    intro g
    exact n (f.unique x y ⟨g,⟨y,f.sub j.1,n.symm,e.symm⟩,
      fun w b l => j.2.2 w b (l.trans e)⟩ j)
  obtain ⟨x,i,y,j,n,e,a⟩ := bad
  refine ⟨x,i,fun g => h ⟨x,g,⟨y,j,n.symm,e.symm⟩,fun w b l => ?_⟩,a,
    fun u k => (h ⟨u,k⟩).elim⟩
  exact unpaired fr piece one f.opt (f.sub b) (by unfold Full; rw [l]; exact a)

include fr piece one cap in
theorem grow (f : Frozen G H D F c) (i : x ∈ H) (out : x ∉ F) (a : Full G H D c x)
    (next : ∀ u, Risk G H D F c u → visits G H D x = visits G H D u) :
    ∃ E, F ⊂ E ∧ ∃ d, Frozen G H D E d := by
  obtain ⟨z,j,e,d,opt,full,same,pair⟩ := passTriple fr piece one cap f.opt i a
  let E := F ∪ insert x (anchors G H x)
  have inc : F ⊆ E := subset_union_left
  have m : x ∈ E := mem_union_right _ (mem_insert_self ..)
  have sub : E ⊆ H := union_subset f.sub (insert_subset i (filter_subset ..))
  have fresh : z ∉ F := fun h => out (f.closed _ h _ i e.symm)
  have fixed (v) (h : v ∈ F) : d v = c v :=
    same v (by rintro rfl; contradiction) (by rintro rfl; contradiction)
  have keep (w) (b : w ∈ F) (p : Paired G H c w) : Paired G H d w := by
    obtain ⟨v,k,l,s⟩ := p
    exact ⟨v,k,l,by rw [fixed w b,fixed v (f.closed _ b _ k l),s]⟩
  have only (u) (h : Risk G H D E d u) : u = z := by
    rcases mem_union.mp h.1 with b|b
    · have old : Risk G H D F c u :=
        ⟨b,h.2.1,fun w k l p => h.2.2 w (inc k) l (keep _ k p)⟩
      exact (h.2.2 x m (next u old) (pair x i (.inl rfl) e.ne)).elim
    by_contra n
    apply h.2.2 u h.1 rfl
    exact pair u (sub h.1) ((mem_insert.mp b).imp_right fun k => (mem_anchors.mp k).2) n
  refine ⟨E,⟨inc,fun he => out (he m)⟩,d,opt,sub,?_,
    fun u h => (only u h).symm ▸ full,fun u v h k => (only u h).trans (only v k).symm⟩
  intro u b v l g
  rcases mem_union.mp b with k|k
  · exact inc (f.closed _ k _ l g)
  by_cases n : x = v
  · exact n ▸ m
  apply mem_union_right
  apply mem_insert_of_mem
  apply mem_anchors.mpr
  refine ⟨l,?_⟩
  rcases mem_insert.mp k with rfl|k
  · exact g
  exact fr.join _ i _ l _ (sub b) n (mem_anchors.mp k).2 g.symm

include fr piece one cap in
theorem freeze [Fintype V] : ∃ c, Best G H D c ∧
    ∀ x ∈ H, ∀ y ∈ H, x ≠ y → visits G H D x = visits G H D y → ¬Full G H D c x := by
  classical
  obtain ⟨c,hc,h⟩ := exists_min_image (univ.filter (Good G H))
    (fun c => (active G H D c).card)
    (by obtain ⟨c,h⟩ := fr.start; exact ⟨c,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
  have start : Frozen G H D ∅ c := by
    refine ⟨⟨(mem_filter.mp hc).2,fun d i => h d (mem_filter.mpr ⟨mem_univ _,i⟩)⟩,
      empty_subset _,?_,?_,?_⟩ <;> simp [Risk]
  let choices := univ.filter fun U => ∃ d, Frozen G H D U d
  obtain ⟨U,k,big⟩ := exists_max_image choices Finset.card
    ⟨∅,mem_filter.mpr ⟨mem_univ _,c,start⟩⟩
  obtain ⟨d,f⟩ := (mem_filter.mp k).2
  refine ⟨d,f.opt,fun x i y j n e a => ?_⟩
  obtain ⟨w,m,out,l,next⟩ := nextVertex fr piece one f ⟨x,i,y,j,n,e,a⟩
  obtain ⟨E,gt,g⟩ := grow fr piece one cap f m out l next
  exact (card_lt_card gt).not_ge (big E (mem_filter.mpr ⟨mem_univ _,g⟩))

end ThreeEdges.Boundary
