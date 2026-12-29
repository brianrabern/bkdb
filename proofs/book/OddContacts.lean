import PaletteBalance
import OddBudget

/-! # Counting singletons in the high cliques of a critical core -/
namespace ThreeEdges.Rotate
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest
open ThreeEdges.Fours ThreeEdges.Cut ThreeEdges.Bits ThreeEdges.TwoExits
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S L D : Finset V}

theorem combined (ls : L ⊆ S) (cap : ∀ x ∈ S, degIn G S x ≤ 5)
    (U : Planned G S L → Finset V) (h : ∀ t, Demand G S L t.val.val (U t))
    (R : Rest G S L → Finset V) (pick : ∀ d, Pick G (S \ L) d.val.val (R d))
    (i : Finset V) :
    2 * loadAt (box G (S \ L)) U i + ∑ j, (slice (box G (S \ L)) (R j) i).card ≤ 9 := by
  classical
  let f : Planned G S L ⊕ Rest G S L → Row G L := Sum.elim Subtype.val Subtype.val
  have inj : Function.Injective f := by
    rintro (a|a) (d|d) e
    · exact congrArg Sum.inl (Subtype.ext e)
    · exact (d.property (show Plan G (S \ L) d.val.val by
        rw [← show a.val = d.val from e]; exact a.property)).elim
    · exact (a.property (show Plan G (S \ L) a.val.val by
        rw [show a.val = d.val from e]; exact d.property)).elim
    · exact congrArg Sum.inr (Subtype.ext e)
  have use : ∀ t, Sum.elim U R t ⊆ ports G (S \ L) (f t).val := by
    rintro (t|t)
    · exact (h t).1
    obtain ⟨B,sub,_,a,m,d,n,e⟩ := pick t
    have inc (v) (p : v ∈ inside G t.val.val B) :
        anchors G (S \ L) v ⊆ ports G (S \ L) t.val.val := by
      intro x k
      obtain ⟨xh,z⟩ := mem_anchors.mp k
      exact mem_filter.mpr ⟨xh,degIn_pos_iff.mpr ⟨v,sub (mem_filter.mp p).1,z.symm⟩⟩
    change R t ⊆ ports G (S \ L) t.val.val
    rw [e]
    exact union_subset (sdiff_subset.trans (inc _ m)) (sdiff_subset.trans (inc _ n))
  have k := contact_budget ls cap inj _ use i
  rw [Fintype.sum_sum_type] at k
  simp only [Sum.elim_inl,Sum.elim_inr] at k
  rw [pair_cost (U := U) (fun t => (h t).2.2.1)] at k
  exact k

omit [Fintype V] in
theorem pick_sub {H R : Finset V} (pick : Pick G H D R) : R ⊆ H := by
  obtain ⟨_,_,_,_,_,_,_,rfl⟩ := pick
  exact union_subset (sdiff_subset.trans (filter_subset ..)) (sdiff_subset.trans (filter_subset ..))

omit [Fintype V] in
theorem few {R : Finset V} (m : Core G S) (sp : SparseFours G S) (sub : D ⊆ lo G S)
    (pick : Pick G (hi G S) D R) (i : Finset V)
    {c : V → Ink} (proper : Proper (hi G S) (box G (hi G S)) c)
    (big : 4 ≤ (slice (box G (hi G S)) (hi G S) i).card) :
    (slice (box G (hi G S)) R i).card ≤ 2 := by
  let b := box G (hi G S)
  let K := slice b (hi G S) i
  have incl : K ⊆ hi G S := filter_subset ..
  have eq (x) (a : x ∈ K) (y) (p : y ∈ K) : b x = b y :=
    (mem_filter.mp a).2.trans (mem_filter.mp p).2.symm
  have inj : Set.InjOn c ↑K := fun x a y p e => by
    by_contra n
    exact proper x (incl a) y (incl p) (eq x a y p) n e
  have four : K.card = 4 := by
    refine le_antisymm ?_ big
    rw [← card_image_iff.mpr inj]
    exact (card_le_univ _).trans (by decide)
  have cl : CliqueOn G K := fun x a y p => adj_of_box (eq x a y p)
  obtain ⟨B,u,_,x,a,y,p,rfl⟩ := pick
  have bound (z) (l : z ∈ inside G D B) : (anchors G K z).card ≤ 1 := by
    have low := sub (u (mem_filter.mp l).1)
    exact sp K four cl (fun _ h => high m (incl h)) z (low_sub low)
      (fun h => (mem_sdiff.mp (incl h)).2 low)
  have inc : slice b (diff (anchors G (hi G S) x) (anchors G (hi G S) y)) i ⊆
      anchors G K x ∪ anchors G K y := by
    intro z hz
    obtain ⟨w,hz⟩ := mem_filter.mp hz
    have step (v) (h : z ∈ anchors G (hi G S) v) : z ∈ anchors G K v :=
      mem_anchors.mpr ⟨mem_filter.mpr ⟨(mem_anchors.mp h).1,hz⟩,(mem_anchors.mp h).2⟩
    rcases mem_union.mp w with l|l
    · exact mem_union_left _ (step x (mem_sdiff.mp l).1)
    exact mem_union_right _ (step y (mem_sdiff.mp l).1)
  exact (card_le_card inc).trans ((card_union_le ..).trans (Nat.add_le_add (bound x a) (bound y p)))

def Concentrated (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :=
  ∀ R : Rest G S (lo G S) → Finset V,
    (∀ d, Pick G (hi G S) d.val.val (R d)) →
      ∃ A, Hard (box G (hi G S)) R A (SparseFours G S)

theorem concentration (m : Core G S) (low : (lo G S).Nonempty) : Concentrated G S := by
  classical
  obtain ⟨x,hx⟩ := low
  obtain ⟨f,b,p⟩ := m.crit.crit.2 x (low_sub hx)
  have inc : hi G S ⊆ S.erase x := by
    intro y a
    obtain ⟨w,n⟩ := mem_sdiff.mp a
    exact mem_erase.mpr ⟨by rintro rfl; contradiction,w⟩
  have col : ColOn G (hi G S) 4 :=
    ⟨f,fun _ a => b _ (inc a),fun _ a _ k => p _ (inc a) _ (inc k)⟩
  intro R pick
  let T := Planned G S (lo G S)
  choose U h using (fun t : T => plan_demand (S := S) Subset.rfl t.val.property t.property)
  have sub (t) : U t ⊆ hi G S := (h t).1.trans (filter_subset ..)
  have pairs (t) (i) : touches (box G (hi G S)) U i t →
      (slice (box G (hi G S)) (U t) i).card = 2 := (h t).2.2.1 i
  have cost := combined low_sub m.degree U h R pick
  have start : ∃ c, Fit (hi G S) (box G (hi G S)) U c :=
    efficient (ready col) sub (fun t => (h t).2.1) pairs (fun i => by
      have k := cost i
      unfold loadAt at k
      unfold hi
      omega)
  have bad : Blocked (hi G S) (box G (hi G S)) U R univ := by
    rintro ⟨c,fit,ok⟩
    exact m.crit.bad (extend_picks Subset.rfl
      (fun x a y k z t => m.cluster x y z (high m a) (high m k) (high m t))
      R pick U h c fit.1 fit.2.2 (fun j => odd_of_sum (ok j (mem_univ _))))
  obtain ⟨A,_,pos,no,k⟩ := least start bad
  refine ⟨A,pos,fun i a => ?_⟩
  obtain ⟨c,ok⟩ := k i a
  obtain ⟨two,half,four,many⟩ :=
    local_bound sub pairs (fun j => pick_sub (pick j)) no ok (cost i)
  refine ⟨two,half,fun sp => ?_,four⟩
  · rcases many with le|⟨_,_,big,j,_,three⟩
    · exact le
    have q := few m sp j.val.property.sub (pick j) i ok.1.1 big
    exact absurd (three.trans q) (by decide)

theorem many_singles (m : Core G S) (low : (lo G S).Nonempty) (sp : SparseFours G S)
    (R : Rest G S (lo G S) → Finset V) (pick : ∀ d, Pick G (hi G S) d.val.val (R d)) :
    ∃ j, 3 * oddCount (box G (hi G S)) (R j) ≤ 5 * singleCount (box G (hi G S)) (R j) := by
  obtain ⟨_,h⟩ := concentration m low R pick
  obtain ⟨j,_,k⟩ := h.witness (l := 3) (r := 5) (Or.inr ⟨sp,rfl,rfl⟩)
  exact ⟨j,k⟩

/-- The remaining excess bounds are hypotheses. -/
theorem book_of_concentration
    (h : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (S : Finset V), Core G S → 5 < S.card → FiveAcross G S → Resists G S →
        Concentrated G S → Bounds G S)
    (k : ℕ) (hk : 9 ≤ k) : Bridge.BKat k := by
  apply book_of_reduced _ k hk
  intro V ft eq G adj S m big five
  rcases (lo G S).eq_empty_or_nonempty with empty|pos
  · have e := m.crit.potential_low_high m.degree
    change potential G S = ((lo G S).card : ℤ) - _ at e
    rw [empty,card_empty] at e
    exact ⟨by omega,fun _ => by omega⟩
  exact h V G S m big five (dependence m pos) (concentration m pos)

end ThreeEdges.Rotate
