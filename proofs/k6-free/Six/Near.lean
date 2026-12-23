import Six.EndBlock

/-! # A local obstruction in a four-critical graph of maximum degree four -/
open Finset Relation BK9.GallaiForest
namespace BK9.Six
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S B : Finset V} {x y : V}

def Near (G : SimpleGraph V) (S : Finset V) (x y : V) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, G.Adj a x ∧ G.Adj b y ∧ (a = b ∨ G.Adj a b)

def lows (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :=
  S.filter fun v => degIn G S v = 3

omit [DecidableEq V] in
theorem low_mem : x ∈ lows G S ↔ x ∈ S ∧ degIn G S x = 3 := mem_filter

/-- If no two highs have a common neighbour, the low subgraph has minimum degree two. -/
theorem low_min (crit : Crit G 3 S) (four : ∀ v ∈ S, degIn G S v ≤ 4)
    (thin : ∀ v ∈ S, degIn G (highs G S) v ≤ 1) (v : V) (hv : v ∈ S) :
    2 ≤ degIn G (lows G S) v := by
  have sub : S ⊆ lows G S ∪ highs G S := by
    intro u hu
    have a := crit.le_degIn hu
    have b := four u hu
    by_cases e : degIn G S u = 3
    · exact mem_union_left _ (low_mem.mpr ⟨hu,e⟩)
    exact mem_union_right _ (mem_highs.mpr ⟨hu,by omega⟩)
  have dis : Disjoint (lows G S) (highs G S) := by
    refine disjoint_left.mpr fun i a b => ?_
    have := (low_mem.mp a).2
    have := (mem_highs.mp b).2
    omega
  have t := (crit.le_degIn hv).trans (degIn_mono sub v)
  rw [degIn_union dis] at t
  have := thin v hv
  omega

/-- Extract a two-connected piece with all but at most one vertex closed in the lows. -/
theorem low_end (crit : Crit G 3 S) (four : ∀ v ∈ S, degIn G S v ≤ 4)
    (thin : ∀ v ∈ S, degIn G (highs G S) v ≤ 1) :
    ∃ B b, EndBlock G (lows G S) B b := by
  classical
  obtain ⟨v,hv⟩ := crit.nonempty
  obtain ⟨a,ha⟩ := (degIn_pos_iff.mp (show 0 < degIn G (lows G S) v from
    lt_of_lt_of_le (by decide) (low_min crit four thin v hv)))
  let D := (lows G S).filter (Reach G (lows G S) a)
  have ad : a ∈ D := mem_filter.mpr ⟨ha.1,.refl⟩
  have conn : ConnOn G D := by
    refine connOn_of_root ad (fun z hz => ?_)
    have k : Reach G (lows G S) a z := (mem_filter.mp hz).2
    clear hz
    induction k with
    | refl => exact .refl
    | tail path e ih => exact ih.tail ⟨e.1,mem_filter.mpr ⟨e.2,path.tail e⟩⟩
  obtain ⟨u,hu,au⟩ := degIn_pos_iff.mp (show 0 < degIn G (lows G S) a from
    lt_of_lt_of_le (by decide) (low_min crit four thin a (low_mem.mp ha.1).1))
  have ud : u ∈ D := mem_filter.mpr ⟨hu,.single ⟨au,hu⟩⟩
  obtain ⟨T,b,h,_⟩ := endBlock_in_lobe D conn ad (mem_erase.mpr ⟨au.ne.symm,ud⟩)
  refine ⟨T,b,h.subset.trans (filter_subset _ _),h.two_le,h.twoConn,h.mem,?_⟩
  intro i hi n j hj ij
  have r : Reach G (lows G S) a i := (mem_filter.mp (h.subset hi)).2
  exact h.closed i hi n j (mem_filter.mpr ⟨hj,r.tail ⟨ij,hj⟩⟩) ij

/-- Any colouring off a two-connected set of lows leaves identical lists on it. -/
theorem same_lists (crit : Crit G 3 S) (sub : B ⊆ lows G S)
    (conn : TwoConnOn G B) (ne : B.Nonempty)
    {c : V → ℕ} (c1 : ∀ v ∈ S \ B, c v < 3)
    (c2 : ∀ u ∈ S \ B, ∀ v ∈ S \ B, G.Adj u v → c u ≠ c v) :
    ∃ L : Finset ℕ, (∀ v ∈ B, left G S B (fun _ => range 3) c v = L ∧
      degIn G B v = L.card) ∧ ¬ ListCol G B (fun _ => L) := by
  let L := left G S B (fun _ => range 3) c
  have no : ¬ ListCol G B L := by
    intro col
    have h : ListCol G S (fun _ => range 3) :=
      glue (fun u hu => mem_range.mpr (c1 u hu)) c2 col
    obtain ⟨d,u,w⟩ := h
    exact crit.1 ⟨d,fun i hi => mem_range.mp (u i hi),w⟩
  have bs := sub.trans (filter_subset _ _)
  have sizes : ∀ v ∈ B, degIn G B v ≤ (L v).card := by
    intro v hv
    exact card_left (L := fun _ => range 3) bs c
      (by rw [(low_mem.mp (sub hv)).2,card_range])
  obtain ⟨F,f⟩ := lists_equal conn ne sizes no
  refine ⟨F,f,?_⟩
  rintro ⟨d,u,w⟩
  exact no ⟨d,fun i hi => (f i hi).1.symm ▸ u i hi,w⟩

/-- Outside the cut vertex of the end block every low has exactly two neighbours
inside it, and its remaining neighbour is high. -/
theorem contacts (crit : Crit G 3 S) (four : ∀ v ∈ S, degIn G S v ≤ 4)
    (thin : ∀ v ∈ S, degIn G (highs G S) v ≤ 1)
    {r : V} (e : EndBlock G (lows G S) B r) (free : G.CliqueFree 3)
    {c : V → ℕ} (c1 : ∀ v ∈ S \ B, c v < 3)
    (c2 : ∀ u ∈ S \ B, ∀ v ∈ S \ B, G.Adj u v → c u ≠ c v) :
    ∃ L : Finset ℕ, ∀ v ∈ B, v ≠ r → degIn G B v = 2 ∧
      ∃ x ∈ S \ B, High G S x ∧ G.Adj v x ∧ range 3 \ {c x} = L := by
  obtain ⟨L,l,no⟩ := same_lists crit e.subset e.twoConn ⟨r,e.mem⟩ c1 c2
  have ub : L.card ≤ 2 := by
    by_contra! h
    apply no
    refine brooks_set e.twoConn.1 (fun v hv => (l v hv).2.le) ?_ ?_
    · intro cl
      obtain ⟨a,ha,b,hb,n⟩ := one_lt_card.mp (show 1 < (anchors G B r).card from
        (show 1 < degIn G B r by rw [(l r e.mem).2]; omega))
      obtain ⟨i,u⟩ := mem_anchors.mp ha
      obtain ⟨j,w⟩ := mem_anchors.mp hb
      exact no_common free u w.symm (cl b j a i n.symm)
    intro odd
    have := odd.2.2.2 r e.mem
    rw [(l r e.mem).2] at this
    omega
  refine ⟨L,fun v hv n => ?_⟩
  obtain ⟨vs,vd⟩ := low_mem.mp (e.subset hv)
  have eq : degIn G B v = 2 := by
    have q : anchors G (lows G S) v ⊆ anchors G B v := by
      intro u hu
      obtain ⟨j,a⟩ := mem_anchors.mp hu
      exact mem_anchors.mpr ⟨e.closed v hv n _ j a,a⟩
    exact le_antisymm ((l v hv).2.le.trans ub) ((low_min crit four thin v vs).trans (card_le_card q))
  have i := degIn_union (G := G) (disjoint_sdiff (s := B) (t := S)) v
  rw [union_sdiff_of_subset (e.subset.trans (filter_subset _ _)),vd,eq] at i
  obtain ⟨x,hx⟩ := card_eq_one.mp (show (anchors G (S \ B) v).card = 1 from
    (show degIn G (S \ B) v = 1 by omega))
  obtain ⟨m,a⟩ := mem_anchors.mp (show x ∈ anchors G (S \ B) v by rw [hx]; simp)
  have xs := (mem_sdiff.mp m).1
  have j : degIn G S x ≠ 3 := fun k => (mem_sdiff.mp m).2
    (e.closed v hv n x (low_mem.mpr ⟨xs,k⟩) a)
  have := crit.le_degIn xs
  have := four x xs
  exact ⟨eq,x,m,⟨xs,by omega⟩,a,by simpa only [left,hx,image_singleton] using (l v hv).1⟩

theorem near_highs (crit : Crit G 3 S) (four : ∀ v ∈ S, degIn G S v ≤ 4)
    (free : G.CliqueFree 3) :
    ∃ x y, High G S x ∧ High G S y ∧ x ≠ y ∧ ¬ G.Adj x y ∧ Near G S x y := by
  by_cases thin : ∀ v ∈ S, degIn G (highs G S) v ≤ 1
  · obtain ⟨T,r,e⟩ := low_end crit four thin
    obtain ⟨c,u,w⟩ := (crit.2 r (low_mem.mp (e.subset e.mem)).1).mono
      (show S \ T ⊆ S.erase r from fun _ h => mem_erase.mpr
        ⟨fun eq => (mem_sdiff.mp h).2 (eq.symm ▸ e.mem),(mem_sdiff.mp h).1⟩)
    obtain ⟨_,f⟩ := contacts crit four thin e free u w
    obtain ⟨a,ha,ar⟩ := exists_mem_ne (show 1 < T.card from e.two_le) r
    obtain ⟨b,hb,br⟩ := exists_mem_ne
      (show 1 < (anchors G T a).card from (show 1 < degIn G T a by rw [(f a ha ar).1]; decide)) r
    obtain ⟨i,ab⟩ := mem_anchors.mp hb
    obtain ⟨x,xm,xh,ax,k⟩ := (f a ha ar).2
    obtain ⟨y,ym,yh,by',l⟩ := (f b i br).2
    have ne : x ≠ y := by
      rintro rfl
      exact no_common free ab ax.symm by'.symm
    have eq : c x = c y := by
      by_contra no
      have m : c x ∈ range 3 \ {c y} := mem_sdiff.mpr ⟨mem_range.mpr (u _ xm),by simpa⟩
      rw [l,← k] at m
      exact (mem_sdiff.mp m).2 (mem_singleton_self _)
    exact ⟨x,y,xh,yh,ne,fun ad => w _ xm _ ym ad eq,a,(low_mem.mp (e.subset ha)).1,
      b,(low_mem.mp (e.subset i)).1,ax,by',Or.inr ab⟩
  push Not at thin
  obtain ⟨v,hv,d⟩ := thin
  obtain ⟨a,ha,b,hb,n⟩ := one_lt_card.mp d
  obtain ⟨i,p⟩ := mem_anchors.mp ha
  obtain ⟨j,q⟩ := mem_anchors.mp hb
  exact ⟨a,b,mem_highs.mp i,mem_highs.mp j,n,no_common free q p.symm,
    v,hv,v,hv,p,q,Or.inl rfl⟩

end BK9.Six
