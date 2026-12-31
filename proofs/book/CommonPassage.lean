import OnePassage

/-! # A common pair for all the cuts, even when the cuts differ -/
namespace ThreeEdges.Boundary.Links
open Function Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest Relation
open ThreeEdges.Support BK9.V3.Partition ThreeEdges.Palette
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D S R A : Finset V} {c : V → ℕ} {a b m : ℕ} {x y z : V}

/-- Contract each exterior component. At most one edge survives for
a switch of a with m, hence the same edge must serve all slots that
have no second copy of a outside the triple. -/
theorem common_pair (col : FourOn G S c)
    (sub : D ⊆ S) (cap : ∀ z ∈ D, degIn G S z ≤ 4) (conn : ConnOn G D) (ne : D.Nonempty) :
    ∃ m < 4, ∃ E, ∀ x, Blocked G S D x → ∀ A, Slot G (S \ D) x A →
      (anchors G A x).image c = (range 4).erase m ∧ Serves G (S \ D) c m E x A := by
  let _ : Nonempty V := ⟨ne.choose⟩
  obtain ⟨m,k,h⟩ := blocked_triple col sub cap conn ne
  obtain ⟨cert,_,paths⟩ := simultaneous col sub cap
  let R := S \ D
  choose! L comp loc using fun y (i : y ∈ R) => component_exists G i
  have same (i) (g : i ∈ R) (j) (d : j ∈ R) (e : G.Adj i j) : L i = L j :=
    (comp i g).unique (comp j d) ((comp i g).closed i (loc i g) j d e) (loc j d)
  have all : ∃ E, ∀ x, Blocked G S D x → ∀ A, Slot G R x A →
      Serves G R c m E x A := by
    apply synchronize _ k
    intro a i n
    obtain ⟨u,v,_,q⟩ := paths a i m k
    refine ⟨{L (u D),L (v D)},fun x hx A g miss => ?_⟩
    have tr := h x hx A g.comp.sub g.sep g.left g.right
    have sym (l w) (d : Step G R D c cert a m u v l w) : Step G R D c cert a m u v w l := by
      rcases d with ⟨r,f,b,o⟩|⟨C,o,g,yv,b⟩
      · exact .inl ⟨f,r,b.symm,by grind⟩
      exact .inr ⟨C,o,g,yv,by grind⟩
    obtain ⟨y,j,e,f,z,r',b',o,walk⟩ := blocked_path hx.1 hx.2.1
      (fun z j e => mem_sdiff.mpr ⟨j,fun t => hx.2.2 _ t e⟩) i n q sym
    have ya : y ∈ A := by_contra fun no => miss (mem_image.mpr
      ⟨y,mem_anchors.mpr ⟨mem_sdiff.mpr ⟨j,no⟩,e⟩,f⟩)
    have za : z ∉ A := by
      intro za
      exact notMem_erase m _ (tr.le (mem_image.mpr ⟨z,mem_anchors.mpr ⟨za,b'⟩,o⟩))
    have right := comp z r'
    have diff : A ≠ L z := fun eq => za (eq.ge (loc z r'))
    have id := g.comp.unique (comp y j) ya (loc y j)
    have eq := project_link conn L same walk
    rw [← id] at eq
    exact ⟨L z,right,diff,(eq.resolve_left diff).symm,z,loc z r',b',o⟩
  obtain ⟨E,e⟩ := all
  exact ⟨m,k,E,fun x i A g => ⟨h x i A g.comp.sub g.sep g.left g.right,e x i A g⟩⟩

/-- A three-contact shore can always be shrunk to a single component. -/
theorem shrink (col : FourOn G S c)
    (sub : D ⊆ S) (cap : ∀ z ∈ D, degIn G S z ≤ 4) (conn : ConnOn G D) (ne : D.Nonempty)
    (hx : Blocked G S D x)
    (sep : ∀ y ∈ A, ∀ z ∈ (S \ D) \ A, ¬ G.Adj y z)
    (l : degIn G A x ≤ 3) (r' : degIn G ((S \ D) \ A) x ≤ 2) :
    ∃ W ⊆ A, Slot G (S \ D) x W ∧ anchors G A x = anchors G W x := by
  obtain ⟨t,k,h⟩ := together_blocked col sub cap
  have full : Component G D D := ⟨Subset.rfl,ne,conn,fun _ _ _ i _ => i⟩
  have size : ((range 4).erase (t D)).card = 3 := by
    rw [card_erase_of_mem (mem_range.mpr (k D full)),card_range]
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
    exact (by decide : ¬ 3 ≤ 2) (three.trans (l.trans r'))
  obtain ⟨y,i,j⟩ := hit
  have inside (z) (path : Reach G W y z) : z ∈ A := by
    induction path with
    | refl => exact j
    | tail _ e ih => exact by_contra fun n => sep _ ih _ (mem_sdiff.mpr ⟨w.sub e.2,n⟩) e.1
  have sub' : W ⊆ A := fun z a => inside z (w.conn _ i _ a)
  have eq := eq_of_subset_of_card_le (filter_subset_filter (G.Adj x) sub') (l.trans three)
  refine ⟨W,sub',⟨w,(degIn_mono sub' _).trans l,?_⟩,eq.symm⟩
  apply le_trans _ r'
  apply card_le_card
  intro y m
  obtain ⟨k',e⟩ := mem_anchors.mp m
  exact mem_anchors.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp k').1,fun u =>
    (mem_sdiff.mp k').2 (mem_anchors.mp (eq.ge (mem_anchors.mpr ⟨u,e⟩))).1⟩,e⟩

#print axioms common_pair
end ThreeEdges.Boundary.Links
