import BoundaryMove

/-! # Three branches of a high triangle cannot meet again -/
namespace ThreeEdges.Boundary
open Function Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest ThreeEdges.Fours ThreeEdges.Bits
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D S L P Q R : Finset V} {x y z : V}
local notation "Hh" => hi G S
local notation "Ll" => lo G S

variable {T : Finset V} {c : V → ℕ}

theorem boundary_sol (d : Component G Ll D) (p : Component G Ll P) (ne : D ≠ P)
    (col : FourOn G (S \ D) c) : ListCol G P (palette G Hh c) := by
  have inc : P ⊆ S \ D := fun _ i =>
    mem_sdiff.mpr ⟨low_sub (p.sub i),fun j => ne (d.unique p j i)⟩
  refine ⟨c,fun v i => mem_sdiff.mpr ⟨mem_range.mpr (col.bound _ (inc i)),?_⟩,
    fun _ i _ j => col.valid _ (inc i) _ (inc j)⟩
  rintro h
  obtain ⟨u,j,e⟩ := mem_image.mp h
  have sub : Hh ⊆ S \ D := sdiff_subset_sdiff Subset.rfl d.sub
  exact col.valid v (inc i) u (sub (mem_anchors.mp j).1) (mem_anchors.mp j).2 e.symm

/-- Each of the three highs joins P to a component from which D is
reachable without P. All three must be responsive away from P.
Paths may merge or have length zero. -/
theorem no_convergence (crit : CriticalOn G S) (deg : ∀ v ∈ S, degIn G S v ≤ 5)
    (tri : ∀ v ∈ Hh, degIn G Hh v = 2) (size : T.card = 3)
    (clique : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → G.Adj i j)
    (d : Component G Ll D) (ne : D ≠ P)
    (all : ∀ i ∈ T, ∃ U, Passage G S U P i ∧ Responsive G U i ∧ Avoiding G S P U D) :
    False := by
  obtain ⟨x,k⟩ := card_pos.mp (show 0 < T.card by omega)
  obtain ⟨_,e,_⟩ := all x k
  have two := fun v i => (tri v i).le
  have b : Base G S D := ⟨crit,d.sub,d.nonempty,two⟩
  obtain ⟨c,col⟩ := b.start
  have sub : T ⊆ Hh := by
    intro v i
    obtain ⟨_,l,_⟩ := all v i
    exact (mem_filter.mp l.port).1
  have highcol : FourOn G Hh c := ⟨fun _ i => col.bound _ (b.outside i),
    fun _ i _ j => col.valid _ (b.outside i) _ (b.outside j)⟩
  have inj : Set.InjOn c ↑T := by
    intro u i v j g
    exact by_contra fun n => highcol.valid _ (sub i) _ (sub j) (clique _ i _ j n) g
  obtain ⟨a,h,m⟩ := not_subset.mp (show ¬range 4 ⊆ T.image c by
    intro s
    have l := (card_le_card s).trans card_image_le
    rw [card_range] at l
    omega)
  have close (i) (j : i ∈ T) (v) (l : v ∈ Hh) (edge : G.Adj i v) : v ∈ T := by
    have eq : T.erase i = anchors G Hh i := by
      apply eq_of_subset_of_card_le
      · intro y q
        obtain ⟨r,f⟩ := mem_erase.mp q
        exact mem_anchors.mpr ⟨sub f,clique i j y f r.symm⟩
      rw [card_erase_of_mem j,size]
      exact two _ (sub j)
    have y := mem_anchors.mpr ⟨l,edge⟩
    rw [← eq] at y
    exact (mem_erase.mp y).2
  have spare (v) (l : v ∈ T) : c v ≠ a := fun r => m (mem_image.mpr ⟨v,l,r⟩)
  have cap (i) (j : i ∈ T) : degIn G P i ≤ 2 := by
    obtain ⟨_,l,_⟩ := all i j
    have := l.budget deg tri
    have := (mem_filter.mp l.port).2
    omega
  obtain ⟨i,j,sol⟩ := spare_preserves (low_piece e.right) highcol
    (boundary_sol d e.right ne col) size.ge inj cap (a := a)
    (fun i j => repaint highcol (mem_range.mp h) (fun v l o => spare v (close i j v l o)))
  obtain ⟨U,r,s,path⟩ := all i j
  obtain ⟨f,w,t⟩ := transport crit two e.right path col
  have fixT (y) (l : y ∈ T) : f y = c y := by
    obtain ⟨_,g,_⟩ := all y l
    exact t y g.other
  have u : Hh ⊆ S \ U := sdiff_subset_sdiff Subset.rfl r.left.sub
  have move : FourOn G Hh (update f i a) := by
    refine repaint ⟨fun _ l => w.bound _ (u l),fun _ l _ z => w.valid _ (u l) _ (u z)⟩
      (mem_range.mp h) ?_
    intro v l o
    have y := close i j v l o
    rw [fixT v y]
    exact spare _ y
  obtain ⟨g,q,z⟩ := r.move crit w s (by rw [fixT _ j]; exact spare i j) move
  have eq (v) (l : v ∈ P) : palette G Hh g v = palette G Hh (update c i a) v := by
    unfold palette
    congr 1
    apply image_congr
    intro y o
    obtain ⟨k',edge⟩ := mem_anchors.mp o
    rw [z y k']
    by_cases n : y = i
    · subst y; simp
    rw [update_of_ne n,update_of_ne n,t y (mem_filter.mpr ⟨k',degIn_pos_iff.mpr ⟨v,l,edge.symm⟩⟩)]
  obtain ⟨f',w',t'⟩ := sol
  have rest : ListCol G P (residual G S P g) := by
    refine ⟨f',fun v l => ?_,t'⟩
    have eq' : anchors G (S \ P) v = anchors G Hh v := by
      ext y
      simp only [mem_anchors,mem_sdiff]
      exact ⟨fun o => ⟨⟨o.1.1,fun k' => o.1.2 (e.right.closed _ l _ k' o.2)⟩,o.2⟩,
        fun o => ⟨⟨o.1.1,fun k' => o.1.2 (e.right.sub k')⟩,o.2⟩⟩
    change f' v ∈ palette G (S \ P) g v
    have same : palette G (S \ P) g v = palette G Hh g v := by unfold palette; rw [eq']
    rw [same,eq v l]
    exact w' v l
  obtain ⟨_,good,_⟩ := finish_piece q rest
  exact crit.bad ⟨_,good.bound,good.valid⟩

theorem no_parallel_face (crit : CriticalOn G S) (deg : ∀ v ∈ S, degIn G S v ≤ 5)
    (tri : ∀ v ∈ Hh, degIn G Hh v = 2) (size : T.card = 3)
    (clique : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → G.Adj i j)
    (all : ∀ i ∈ T, Passage G S D P i)
    (hit : ∀ i ∈ T, Responsive G D i) : False := by
  obtain ⟨x,k⟩ := card_pos.mp (show 0 < T.card by omega)
  exact no_convergence crit deg tri size clique (all x k).left (all x k).ne
    (fun i j => ⟨D,all i j,hit i j,.refl⟩)

/-- No assumption on contacts outside the triangle, or on the lengths of the bridges. -/
theorem no_parallel_triangle (crit : CriticalOn G S) (deg : ∀ v ∈ S, degIn G S v ≤ 5)
    (tri : ∀ v ∈ Hh, degIn G Hh v = 2) (size : T.card = 3)
    (clique : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → G.Adj i j)
    (all : ∀ i ∈ T, Passage G S D P i) : False := by
  by_cases h : ∀ i ∈ T, Responsive G D i
  · exact no_parallel_face crit deg tri size clique all h
  push Not at h
  obtain ⟨x,i,n⟩ := h
  have r := ((all x i).asymmetric deg tri n).2.2
  apply no_parallel_face crit deg tri size clique (fun j m => (all j m).rev)
  intro j m
  by_contra k
  have l := ((all j m).rev.asymmetric deg tri k).2.2
  exact n ((all x i).reverse_response crit (fun _ u => (tri _ u).le) r
    (.single ⟨j,(all j m).rev,l⟩))

/-- No such graph with just two low components, even allowing separating pairs. -/
theorem no_two_components (crit : CriticalOn G S) (deg : ∀ v ∈ S, degIn G S v ≤ 5)
    (cl : HighClusters G S) (big : (Hh).Nonempty) (tri : ∀ v ∈ Hh, degIn G Hh v = 2)
    (pair : TwoPieces G S) (d : Component G Ll D) (p : Component G Ll P)
    (ne : D ≠ P) (all : D ∪ P = Ll) :
    False := by
  have hi5 (v) (j : v ∈ Hh) : HighAt G S v := by
    obtain ⟨u,n⟩ := mem_sdiff.mp j
    exact ⟨u,le_antisymm (deg _ u) (lt_of_le_of_ne (crit.min_degree u)
      (fun e => n (mem_filter.mpr ⟨u,e.symm⟩)))⟩
  have either (U) (u : Component G Ll U) : U = D ∨ U = P := by
    obtain ⟨v,i⟩ := u.nonempty
    rcases mem_union.mp (all.symm ▸ u.sub i : v ∈ D ∪ P) with k|k
    · exact .inl (u.unique d i k)
    exact .inr (u.unique p i k)
  have same (v) (h : v ∈ Hh) : Passage G S D P v := by
    obtain ⟨U,W,u,w,k,l,r,g⟩ := pair v h
    have e : Passage G S U W v := ⟨u,w,k,mem_filter.mpr ⟨h,l⟩,mem_filter.mpr ⟨h,r⟩,g⟩
    rcases either _ u with rfl|rfl <;> rcases either _ w with rfl|rfl
    · contradiction
    · exact e
    · exact e.rev
    contradiction
  obtain ⟨x,i⟩ := big
  let T := insert x (anchors G Hh x)
  have size : T.card = 3 := by
    unfold T
    rw [card_insert_of_notMem (by simp [mem_anchors] : x ∉ anchors G Hh x)]
    exact congrArg Nat.succ (tri x i)
  have sub : T ⊆ Hh := insert_subset i (filter_subset ..)
  apply no_parallel_triangle crit deg tri size _ (fun v h => same v (sub h))
  intro v j w k n
  have a := hi5 _ (sub j)
  have b := hi5 _ (sub k)
  rcases mem_insert.mp j with rfl|j
  · exact (mem_anchors.mp ((mem_insert.mp k).resolve_left n.symm)).2
  rcases mem_insert.mp k with rfl|k
  · exact (mem_anchors.mp j).2.symm
  exact cl _ _ _ a b (hi5 _ i) n (mem_anchors.mp j).2.symm (mem_anchors.mp k).2.symm

variable {A : Finset (Finset V)}

theorem Terminal.avoiding (t : Terminal G S A) (i : Q ∈ A) (j : D ∈ A)
    (n : P ∉ A) : Avoiding G S P Q D := by
  have f (U) (r : CanReach G S Q U) : U ∈ A ∧ Avoiding G S P Q U := by
    induction r with
    | refl => exact ⟨i,.refl⟩
    | @tail W B _ step h =>
      have l := t.closed W h.1 B step
      exact ⟨l,h.2.tail ⟨fun e => n (e ▸ h.1),fun e => n (e ▸ l),step⟩⟩
  exact (f _ (t.paths Q i D j)).2

/-- The cut is entirely one-way, with at least four distinct highs.
From each outside component it takes at most two vertices of any triangle. -/
def SparseCut (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (A : Finset (Finset V)) : Prop :=
  OneWayCut G S A ∧
  ∀ P ∉ A, ∀ T : Finset V, T.card = 3 →
    (∀ i ∈ T, ∀ j ∈ T, i ≠ j → G.Adj i j) →
    ¬∀ i ∈ T, ∃ D ∈ A, Passage G S D P i

theorem Terminal.sparse (t : Terminal G S A) (cut : OneWayCut G S A)
    (crit : CriticalOn G S) (deg : ∀ v ∈ S, degIn G S v ≤ 5)
    (tri : ∀ v ∈ Hh, degIn G Hh v = 2) : SparseCut G S A := by
  refine ⟨cut,?_⟩
  intro P n T size clique all
  obtain ⟨D,j⟩ := t.some
  apply no_convergence crit deg tri size clique (t.members _ j) (show D ≠ P from fun h => n (h ▸ j))
  intro i k
  obtain ⟨U,l,e⟩ := all i k
  exact ⟨U,e,(t.cross deg tri l n e).2.2,t.avoiding l j n⟩

open ThreeEdges.Cut
theorem sparse_cut_ore (crit : CriticalOn G S) (deg : ∀ v ∈ S, degIn G S v ≤ 5)
    (cl : HighClusters G S) (big : 3 ≤ (Hh).card) (tri : ∀ v ∈ Hh, degIn G Hh v = 2)
    (pair : TwoPieces G S) (escape : ∀ A, ¬SparseCut G S A) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ¬ConnOn G ((S.erase x).erase y) ∧
      ∃ (F : SimpleGraph V) (A : Finset V) (K : SimpleGraph V) (B : Finset V),
        OreJoin G S F A K B x y ∧ CriticalOn F A ∧ CriticalOn K (insert x B) ∧
        A.card < S.card ∧ (insert x B).card < S.card := by
  have t : ¬NoPair G S := by
    intro h
    obtain ⟨_,u,k⟩ := terminal_cut ⟨crit,deg,cl,h⟩ big tri pair
    exact escape _ (u.sparse k crit deg tri)
  unfold NoPair at t
  push Not at t
  obtain ⟨x,i,y,j,n,g⟩ := t
  exact ⟨x,i,y,j,n,g,crit.ore_split i j n g⟩

#print axioms no_convergence
#print axioms no_parallel_triangle
#print axioms no_two_components
#print axioms sparse_cut_ore
end ThreeEdges.Boundary
