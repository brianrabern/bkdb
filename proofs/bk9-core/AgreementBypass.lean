import AgreementDetour

/-! Erase the entire residual low component of the third terminal,
keeping the other two terminals. The surviving path between high
terminals must go through another component. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest
open Reopen.Door.Clear.Tri
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S R W D : Finset V} {x y z t : V}

theorem Fan.minimal (p : Fan G S D t) (h : Least G S) :
    ∃ W ⊆ S \ D, MinimalPins G S W := by
  obtain ⟨A,a,k⟩ := exists_subset_card_eq (p.many h)
  have loss {v} (m : v ∈ A) : degIn G (S \ D) v < degIn G S v := by
    have sum := degIn_union (G := G) (disjoint_sdiff (s := D) (t := S)) v
    rw [union_sdiff_of_subset p.sub,p.once h (a m)] at sum
    omega
  have pin : TriplePin G S (S \ D) := by
    refine ⟨A,k,fun _ m => (Fan.mem (a m)).1,fun _ m => loss m,fun c g i m j n => ?_⟩
    by_cases d : i = j
    · rw [d]
    exact (p.agree h (a m) (a n) d).2.2.2 c g
  exact pin.minimize (sdiff_ssubset p.sub (card_pos.mp (by rw [p.size]; decide)))

noncomputable def fringe (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V)
    (x y z : V) := region G ((R.filter fun i => degIn G R i ≤ 4) \ {x,y}) z

theorem MinimalPins.avoidThird (p : MinimalPins G S R) (h : Least G S)
    (a : ForcedPair G R x y) (lx : degIn G R x < degIn G S x)
    (ly : degIn G R y < degIn G S y) (m : z ∈ R) (dx : z ≠ x) (dy : z ≠ y)
    (small : degIn G R z ≤ 4) :
    Reach G (R \ fringe G R x y z) x y := by
  have k : z ∈ (R.filter fun i => degIn G R i ≤ 4) \ {x,y} :=
    mem_sdiff.mpr ⟨mem_filter.mpr ⟨m,small⟩,by simp [dx,dy]⟩
  exact p.detour h a lx ly ((regionSub k).trans (sdiff_subset.trans (filter_subset ..)))
    (linked k) (fun n => (mem_sdiff.mp (regionSub k n)).2 (by simp))
    (fun n => (mem_sdiff.mp (regionSub k n)).2 (by simp))
    (fun _ n => (mem_filter.mp (mem_sdiff.mp (regionSub k n)).1).2)

omit [Fintype V] [DecidableEq V] in
theorem leaveClique (h : Frame G S) (hx : HighAt G S x) (mx : x ∈ W)
    (path : Reach G W x y) (xy : x ≠ y) (miss : ¬ G.Adj x y) :
    ∃ i ∈ W, ¬ HighAt G S i ∧ ∃ u ∈ W, HighAt G S u ∧ Near G x u ∧ G.Adj u i := by
  by_contra! no
  suffices HighAt G S y ∧ Near G x y from this.2.elim xy miss
  clear xy miss
  induction path with
  | refl => exact ⟨hx,.inl rfl⟩
  | @tail u i r e ih =>
    have hi : HighAt G S i := Classical.byContradiction fun k =>
      no i e.2 k u (Reach.mem r mx) ih.1 ih.2 e.1
    exact ⟨hi,across h hx ih.1 hi e.1 ih.2⟩

theorem MinimalPins.bypass (p : MinimalPins G S R) (h : Least G S)
    (a : ForcedPair G R x y) (hx : HighAt G S x)
    (lx : degIn G R x < degIn G S x) (ly : degIn G R y < degIn G S y)
    (m : z ∈ R) (dx : z ≠ x) (dy : z ≠ y) (small : degIn G R z ≤ 4) :
    ∃ i ∈ R \ fringe G R x y z, i ∈ lowPart G 4 S ∧
      ∃ u ∈ R \ fringe G R x y z, HighAt G S u ∧ Near G x u ∧ G.Adj u i := by
  have k : z ∈ (R.filter fun i => degIn G R i ≤ 4) \ {x,y} :=
    mem_sdiff.mpr ⟨mem_filter.mpr ⟨m,small⟩,by simp [dx,dy]⟩
  have mx : x ∈ R \ fringe G R x y z :=
    mem_sdiff.mpr ⟨a.1,fun n => (mem_sdiff.mp (regionSub k n)).2 (by simp)⟩
  obtain ⟨i,n,g,e⟩ := leaveClique h.frame hx mx (p.avoidThird h a lx ly m dx dy small)
    a.2.2.1 (a.missing (h.crit.colour_proper p.1)).missing
  have s := p.1.1 (mem_sdiff.mp n).1
  have : degIn G S i ≠ 5 := fun d => g ⟨s,d⟩
  have := h.crit.min_degree s
  have := h.frame.cap i s
  exact ⟨i,n,mem_filter.mpr ⟨s,by omega⟩,e⟩

theorem MinimalPins.ends (p : MinimalPins G S R) (h : Least G S) :
    ∃ x y z, HighAt G S x ∧ HighAt G S y ∧ ForcedPair G R x y ∧ ForcedPair G R x z ∧
    y ≠ z ∧ degIn G R x < degIn G S x ∧ degIn G R y < degIn G S y ∧
    degIn G R z < degIn G S z := by
  obtain ⟨P,sz,s,l,k⟩ := p.2.1
  have two {i j} (m : i ∈ P) (n : j ∈ P) (d : i ≠ j) :
      HighAt G S i ∨ HighAt G S j := by
    have small {v} (a : v ∈ P) (lo : ¬ HighAt G S v) : degIn G R v ≤ 3 := by
      have u := p.1.1 (s a)
      have : degIn G S v ≠ 5 := fun e => lo ⟨u,e⟩
      have := l v a
      have := h.frame.cap v u
      omega
    by_contra! no
    obtain ⟨c,hc,diff⟩ := h.flexible p.1 (s m) (s n) d (small m no.1) (small n no.2)
    exact diff (k _ hc _ m _ n)
  have pair : ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧ HighAt G S x ∧ HighAt G S y := by
    obtain ⟨i,m⟩ := card_pos.mp (show 0 < P.card by omega)
    obtain ⟨j,n,d⟩ := exists_mem_ne (show 1 < P.card by omega) i
    obtain ⟨w,b,o⟩ := exists_mem_notMem_of_card_lt_card
      ((card_pair d).trans_lt (show 2 < P.card by omega))
    simp only [mem_insert,mem_singleton,not_or] at o
    rcases two n m d with hj|hi
    · rcases two b m o.2 with hw|hi
      · exact ⟨w,b,j,n,o.1,hw,hj⟩
      exact ⟨j,n,i,m,d,hj,hi⟩
    rcases two b n o.1 with hw|hj
    · exact ⟨w,b,i,m,o.2,hw,hi⟩
    exact ⟨j,n,i,m,d,hj,hi⟩
  obtain ⟨x,m,y,n,d,hx,hy⟩ := pair
  obtain ⟨z,b,o⟩ := exists_mem_notMem_of_card_lt_card
    ((card_pair d).trans_lt (show 2 < P.card by omega))
  simp only [mem_insert,mem_singleton,not_or] at o
  exact ⟨x,y,z,hx,hy,⟨s m,s n,d,fun _ g => k _ g _ m _ n⟩,
    ⟨s m,s b,Ne.symm o.1,fun _ g => k _ g _ m _ b⟩,Ne.symm o.2,l _ m,l _ n,l _ b⟩

theorem Fan.detour (f : Fan G S D t) (h : Least G S) :
    ∃ W ⊆ S \ D, ∃ x y z, MinimalPins G S W ∧ HighAt G S x ∧ HighAt G S y ∧
      ForcedPair G W x y ∧ ForcedPair G W x z ∧ y ≠ z ∧
      Reach G (W \ fringe G W x y z) x y ∧
      ∃ i ∈ W \ fringe G W x y z, i ∈ lowPart G 4 S ∧
        ∃ u ∈ W \ fringe G W x y z, HighAt G S u ∧ Near G x u ∧ G.Adj u i := by
  obtain ⟨W,s,p⟩ := f.minimal h
  obtain ⟨x,y,z,hx,hy,a,b,d,l,r,k⟩ := p.ends h
  have cap := h.frame.cap z (p.1.1 b.2.1)
  have small : degIn G W z ≤ 4 := by omega
  exact ⟨W,s,x,y,z,p,hx,hy,a,b,d,p.avoidThird h a l r b.2.1 b.2.2.1.symm d.symm small,
    p.bypass h a hx l r b.2.1 b.2.2.1.symm d.symm small⟩

end BK9.V3.Agreement
