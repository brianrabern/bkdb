import AgreementBudget

/-! A singleton low component forces at least two other low components. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S R W D A : Finset V} {x y z i u v : V} {c : V → ℕ}

open Static Reopen.Door.Clear.Tri

omit [Fintype V] [DecidableEq V] in
theorem chainNear (f : Frame G S) (a : HighAt G S x) (b : HighAt G S y) (d : HighAt G S z)
    (l : Near G x y) (r : Near G y z) : Near G x z := by
  rcases r with rfl|e
  · exact l
  exact across f a b d e l

theorem Least.threeClasses (h : Least G S) (l : x ∈ lowPart G 4 S)
    (sub : R ⊂ S) (sz : A.card = 3)
    (pins : ∀ u ∈ A, HighAt G S u ∧ ForcedPair G R x u ∧ DoubleAt G S x u) :
    2 ≤ (components G (lowPart G 4 S \ {x})).card := by
  have get (u) (m : u ∈ A) :
      ∃ v, HighAt G S v ∧ G.Adj x v ∧ Near G u v := by
    obtain ⟨Q,hi,_,cl,n,v,b,e⟩ := (pins u m).2.2
    exact ⟨v,hi _ b,e,or_iff_not_imp_left.mpr (cl _ n _ b)⟩
  choose! f hi e near using get
  obtain ⟨c,g,d⟩ := h.crit.colour_proper sub
  have hc : FourOn G R c := ⟨g,d⟩
  have distinct {i j} (m : i ∈ A) (n : j ∈ A) (ne : i ≠ j) : ¬Near G (f i) (f j) := by
    intro eq
    obtain ⟨a,p,_⟩ := pins i m
    obtain ⟨b,q,_⟩ := pins j n
    have right : Near G (f j) j := (near j n).imp Eq.symm Adj.symm
    have t := chainNear h.frame a (hi j n) b
      (chainNear h.frame a (hi i m) (hi j n) (near i m) eq) right
    exact hc.valid i p.2.1 j q.2.1 (t.resolve_left ne)
      ((p.2.2.2 c hc).symm.trans (q.2.2.2 c hc))
  have inj : Set.InjOn f ↑A := fun _ m _ n t => by
    by_contra ne
    exact distinct m n ne (.inl t)
  have inc : A.image f ⊆ anchors G (highs G S) x := by
    intro i m
    obtain ⟨j,n,rfl⟩ := mem_image.mp m
    exact mem_anchors.mpr ⟨mem_filter.mpr (hi j n),e _ n⟩
  have cn : ConnOn G {x} := fun i m j n => by rw [mem_singleton.mp m,mem_singleton.mp n]
  have k := h.cost (singleton_subset_iff.mpr l) cn (mem_singleton_self x) inc (by
    intro i m j n ne g
    obtain ⟨u,a,rfl⟩ := mem_image.mp m
    obtain ⟨v,b,rfl⟩ := mem_image.mp n
    exact distinct a b (fun eq => ne (congrArg f eq)) (.inr g))
  rw [card_image_of_injOn inj,sz] at k
  omega

omit [DecidableRel G.Adj] in
theorem oneComponent (cn : ConnOn G D) : (components G D).card ≤ 1 := by
  apply card_le_one.mpr
  intro A m B n
  obtain ⟨i,a,rfl⟩ := mem_image.mp m
  obtain ⟨j,b,rfl⟩ := mem_image.mp n
  ext k
  rw [inRegion,inRegion]
  exact ⟨fun p => (cn j b i a).trans p,fun p => (cn i a j b).trans p⟩

theorem Least.isolated (h : Least G S) (l : x ∈ lowPart G 4 S)
    (alone : ∀ i ∈ lowPart G 4 S, ¬G.Adj x i) :
    ¬ ConnOn G (lowPart G 4 S \ {x}) := by
  intro cn
  let D := lowPart G 4 S \ {x}
  let W := (S \ D).erase x
  have low : D ⊆ lowPart G 4 S := sdiff_subset
  have a : x ∈ S \ D := mem_sdiff.mpr ⟨(mem_filter.mp l).1,
    fun m => (mem_sdiff.mp m).2 (mem_singleton_self x)⟩
  have high (i) (m : i ∈ W) : HighAt G S i := by
    obtain ⟨d,n⟩ := mem_erase.mp m
    obtain ⟨s,o⟩ := mem_sdiff.mp n
    rw [← h.parts.2] at s
    exact mem_filter.mp ((mem_union.mp s).resolve_left fun k =>
      o (mem_sdiff.mpr ⟨k,fun u => d (mem_singleton.mp u)⟩))
  have inW {i} (m : i ∈ anchors G S x) : i ∈ anchors G W x := by
    obtain ⟨s,e⟩ := mem_anchors.mp m
    exact mem_anchors.mpr ⟨mem_erase.mpr ⟨e.ne.symm,mem_sdiff.mpr ⟨s,
      fun n => alone i (low n) e⟩⟩,e⟩
  have cl : CliqueOn G (anchors G S x) := by
    intro i m j n ne
    by_contra miss
    have im := (mem_anchors.mp (inW m)).1
    have sep : ¬Reach G W i j := by
      intro path
      obtain ⟨k,r,f,_⟩ := leaveClique h.frame (high i im) im path ne miss
      exact f (high _ r)
    obtain ⟨y,b,g⟩ := bridge_of_split h.crit low cn l a (inW m) (inW n) sep
    obtain ⟨ym,e⟩ := mem_anchors.mp b
    rcases h.bridgeCases low cn l a (mem_erase.mp ym).2 e g with ⟨T,_,p⟩|⟨C,_,_,P,sz,t⟩
    · obtain ⟨u,r⟩ := card_pos.mp (show 0 < T.card by rw [p.size]; decide)
      exact alone u (p.low r) (p.all u r)
    have sub : (S \ C).erase y ⊂ S := Finset.ssubset_of_subset_of_ssubset
      (erase_subset_erase _ sdiff_subset) (erase_ssubset (mem_sdiff.mp (mem_erase.mp ym).2).1)
    exact (oneComponent cn).not_gt (h.threeClasses l sub sz
      (fun u r => ⟨(t u r).1,(t u r).2.2⟩))
  have o : x ∉ anchors G S x := fun m => (mem_anchors.mp m).2.ne rfl
  exact h.noFive (T := insert x (anchors G S x)) (insert_subset (mem_filter.mp l).1 (filter_subset ..))
    (by rw [card_insert_of_notMem o]; exact congrArg (· + 1) (mem_filter.mp l).2)
    (extend_clique cl (fun _ m => (mem_anchors.mp m).2))

end BK9.V3.Agreement
