import HighSeven.Regularity

/-! ## OutOfMarks -/

section
open Finset
namespace BK9.F.Anchor
open Reverse Reverse.Choice K6Free Quota
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {X Y W U : Finset (Finset V)} {D Q R A B T Z : Finset V} {z i j : V} {c : V → ℕ} {a : ℕ}

variable {J : Finset V}

theorem Omission.theorem32 [Fintype V] (h : Omission G D z X)
    (six : ∀ Q ⊆ D ∪ insert z (cut X), ¬ G.IsNClique 6 Q)
    (once : ∀ Q ∈ X, ∀ R ∈ X, degIn G Q z = 3 → degIn G R z = 3 → Q = R) :
    5 ≤ degIn G D z ∧ degIn G (cut X) z ≤ 1 := by
  have few (Q) (q : Q ∈ X) : degIn G Q z ≤ 3 := by
    by_contra! bad
    have f : degIn G Q z ≠ 4 := h.noFour q
    have t : Q ⊆ anchors G Q z := by
      have sz := (h.cl _ q).card_eq
      unfold degIn at bad f
      exact (eq_of_subset_of_card_le (filter_subset ..) (show Q.card ≤ (anchors G Q z).card by
        omega)).symm.subset
    exact six _ (show insert z Q ⊆ D ∪ insert z (cut X) from
      (insert_subset_insert _ (cut_mem q)).trans subset_union_right)
      ((h.cl _ q).insert fun _ m => (mem_anchors.mp (t m)).2)
  have e := h.small few once
  have l := h.lim
  rw [degIn_union h.apart] at l
  exact ⟨e,by omega⟩

omit [DecidableRel G.Adj] in
theorem split (n : Nodes G (J.erase z) X) (m : z ∈ J) :
    keep (J.erase z) X ∪ insert z (cut X) = J := by
  rw [union_insert,keep,sdiff_union_of_subset n.sub,insert_erase m]

theorem of_nodes (n : Nodes G (J.erase z) X) (s : Strict G (J.erase z) X)
    (bad : ¬ ColOn G J 5) (cap : ∀ i ∈ J, degIn G J i ≤ 6)
    (rem : z ∈ removable G J 5) : Omission G (keep (J.erase z) X) z X := by
  obtain ⟨m,k⟩ := mem_removable.mp rem
  have a := split n m
  have e : cut X ∪ keep (J.erase z) X = J.erase z := union_sdiff_of_subset n.sub
  refine ⟨grouped n,?_,fun t => notMem_erase _ _ (n.sub t),disjoint_sdiff,
    fun t => notMem_erase _ _ (sdiff_subset t),?_,s,k.mono sdiff_subset,by rwa [a]⟩
  · intro i j
    rw [e,insert_erase m]
    exact cap _ (mem_erase.mp (n.sub j)).2
  rw [e,degIn_erase_self]
  exact cap _ m

theorem omission [Fintype V] (m : Minimum G) (n : Nodes G (J.erase z) X)
    (s : Strict G (J.erase z) X) (bad : ¬ ColOn G J 5)
    (cap : ∀ i ∈ J, degIn G J i ≤ 6) (six : ∀ Q ⊆ J, ¬ G.IsNClique 6 Q)
    (rem : z ∈ removable G J 5) :
    5 ≤ degIn G (keep (J.erase z) X) z ∧ degIn G (cut X) z ≤ 1 :=
  (of_nodes n s bad cap rem).theorem32 (by rw [split n (mem_removable.mp rem).1];exact six)
    (fun Q q R r => BK9.F.Parts.noDoubleNode m (n _ q) (n _ r) (notMem_erase _ _))

end BK9.F.Anchor

end

/-! ## Credit -/

section
/- Adapt the rank optimisation from the verified Reverse.Density, Essential
and Releases to credit 13. Keep the two opposite choices of maximiser. -/
open Finset
namespace BK9.F.Credit
open Reverse K6Free
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D E Q R J : Finset V} {X Y : Finset (Finset V)}
def score (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) (X : Finset (Finset V)) :=
  e2 G (keep D X) + 26 * X.card

structure Peak (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V)
    (X : Finset (Finset V)) : Prop where
  nodes : Nodes G D X
  best : ∀ Y, Nodes G D Y → score G D Y ≤ score G D X

structure Marks (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V)
    (X : Finset (Finset V)) : Prop extends Peak G D X where
  few : ∀ Y, Peak G D Y → X.card ≤ Y.card

theorem score_super (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V)
    (X Y : Finset (Finset V)) :
    score G D X + score G D Y ≤ score G D (X ∩ Y) + score G D (X ∪ Y) := by
  have h1 : keep D X ∪ keep D Y ⊆ keep D (X ∩ Y) := by
    intro v
    simp [keep,cut]
    grind
  have h2 : keep D X ∩ keep D Y ⊆ keep D (X ∪ Y) := by
    intro v
    simp [keep,cut]
    grind
  have := e2_super G (keep D X) (keep D Y)
  have := e2_mono G h1
  have := e2_mono G h2
  have := card_union_add_card_inter X Y
  unfold score
  omega

theorem Peak.lattice (h : Peak G D X) (g : Peak G D Y) :
    Peak G D (X ∩ Y) ∧ Peak G D (X ∪ Y) := by
  have a := h.nodes.mono (inter_subset_left (s₂ := Y))
  have b : Nodes G D (X ∪ Y) := fun Q hQ =>
    (mem_union.mp hQ).elim (h.nodes Q) (g.nodes Q)
  have := score_super G D X Y
  have := h.best _ a
  have := g.best _ b
  have := g.best _ h.nodes
  refine ⟨⟨a,fun Z hz => ?_⟩,⟨b,fun Z hz => ?_⟩⟩ <;> have := h.best Z hz <;> omega

theorem Marks.le (h : Marks G D X) (g : Peak G D Y) : X ⊆ Y := by
  have eq := eq_of_subset_of_card_le inter_subset_left (h.few _ (h.toPeak.lattice g).1)
  exact eq ▸ inter_subset_right

theorem Marks.strict (h : Marks G D X) (s : Y ⊂ X) : score G D Y < score G D X := by
  have n := h.nodes.mono s.1
  by_contra! he
  exact (card_lt_card s).not_ge (h.few Y ⟨n, fun Z hz => (h.best Z hz).trans he⟩)

variable [Fintype V]
theorem marks_exists (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) :
    ∃ X, Marks G D X := by
  classical
  let P := univ.filter (Nodes G D)
  have a : Nodes G D ∅ := fun _ h => (notMem_empty _ h).elim
  obtain ⟨Y,hy,hmax⟩ := exists_max_image P (score G D) ⟨∅,mem_filter.mpr ⟨mem_univ _,a⟩⟩
  have y : Peak G D Y := ⟨(mem_filter.mp hy).2,fun T ht =>
    hmax T (mem_filter.mpr ⟨mem_univ _,ht⟩)⟩
  obtain ⟨X,hx,hm⟩ := exists_min_image (univ.filter (Peak G D)) card
    ⟨Y,mem_filter.mpr ⟨mem_univ _,y⟩⟩
  exact ⟨X,(mem_filter.mp hx).2,fun T ht => hm _ (mem_filter.mpr ⟨mem_univ _,ht⟩)⟩

/-- Optimise D after maximising the side H. Compare all competing splits
including all markings attaining the largest retained set. -/
structure Best (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V)
    (X : Finset (Finset V)) : Prop where
  split : MaxSplit G D
  marks : Marks G D X
  minScore : ∀ E Y, MaxSplit G E → Marks G E Y → score G D X ≤ score G E Y
  minKeep : ∀ E Y, MaxSplit G E → Marks G E Y → score G E Y = score G D X →
    (keep D X).card ≤ (keep E Y).card

theorem best_exists (g : Minimum G) : ∃ D X, Best G D X := by
  classical
  let P : Finset (Finset V × Finset (Finset V)) :=
    univ.filter fun t => MaxSplit G t.1 ∧ Marks G t.1 t.2
  obtain ⟨D,hd⟩ := g.maxSplit
  obtain ⟨X,hx⟩ := marks_exists G D
  let f := fun t : Finset V × Finset (Finset V) => score G t.1 t.2
  obtain ⟨s,hs,hm⟩ := exists_min_image P f
    ⟨(D,X),mem_filter.mpr ⟨mem_univ _,hd,hx⟩⟩
  obtain ⟨⟨E,Y⟩,he,hk⟩ := exists_min_image (P.filter fun t => f t = f s)
    (fun t => (keep t.1 t.2).card) ⟨s,mem_filter.mpr ⟨hs,rfl⟩⟩
  obtain ⟨hp,hf⟩ := mem_filter.mp he
  obtain ⟨hE,hY⟩ := (mem_filter.mp hp).2
  refine ⟨E,Y,hE,hY,fun F Z hF hZ => ?_,fun F Z hF hZ hz => ?_⟩
  · exact (show f (E,Y) ≤ f (F,Z) from hf.le.trans
      (hm _ (mem_filter.mpr ⟨mem_univ _,hF,hZ⟩)))
  · exact hk (F,Z) (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hF,hZ⟩, hz.trans hf⟩)

section
omit [Fintype V]
structure Inner (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V)
    (X : Finset (Finset V)) : Prop extends Peak G D X where
  most : ∀ Y, Peak G D Y → Y.card ≤ X.card

theorem Inner.ge (h : Inner G D X) (g : Peak G D Y) : Y ⊆ X :=
  (subset_union_right (s₁ := X)).trans
    (eq_of_subset_of_card_le subset_union_left (h.most _ (h.toPeak.lattice g).2)).symm.subset

theorem inner_exists [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) :
    ∃ X, Inner G D X := by
  classical
  obtain ⟨Y,m⟩ := marks_exists G D
  obtain ⟨X,hx,hm⟩ := exists_max_image (univ.filter (Peak G D)) card
    ⟨Y,mem_filter.mpr ⟨mem_univ _,m.toPeak⟩⟩
  exact ⟨X,(mem_filter.mp hx).2,fun T ht => hm _ (mem_filter.mpr ⟨mem_univ _,ht⟩)⟩

theorem Peak.eq (h : Peak G D X) (j : Peak G D Y) : score G D X = score G D Y :=
  (j.best _ h.nodes).antisymm (h.best _ j.nodes)

theorem Marks.eq (m : Marks G J X) (n : Marks G J Y) : X = Y :=
  Subset.antisymm (m.le n.toPeak) (n.le m.toPeak)

end
theorem Best.change (m : Best G D X) (sp : MaxSplit G J) (n : Marks G J Y)
    (eq : score G J Y = score G D X) (sz : (keep J Y).card = (keep D X).card) :
    Best G J Y := by
  refine ⟨sp,n,fun F Z a b => eq.le.trans (m.minScore F Z a b),fun F Z a b e => ?_⟩
  exact sz.le.trans (m.minKeep F Z a b (e.trans eq))

end BK9.F.Credit

end

/-! ## Largest -/

section
open Finset
namespace BK9.F.Credit
open Reverse K6Free
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D E J L Q P R A B : Finset V} {X Y Z W : Finset (Finset V)} {y z v : V}

theorem difference (n : Nodes G D X) (s : Y ⊆ X) :
    score G D (X \ Y) + 26*Y.card = score G D X + expense G (keep D X) Y := by
  unfold score expense
  rw [n.restore s,edges_join G (keep_disjoint _ s),links_symm]
  have := card_sdiff_add_card_eq_card s
  omega

theorem Marks.sparse (h : Marks G D X) : Strict G D X := by
  intro Y s k
  have := difference h.nodes s
  have := h.strict (sdiff_ssubset s k)
  omega

theorem Peak.sparse (h : Peak G D X) : Sparse G D X := by
  intro Y s
  have := difference h.nodes s
  have := h.best (X \ Y) (h.nodes.mono sdiff_subset)
  omega

theorem Inner.contains (h : Inner G D X) (n : Nodes G D Y) (a : Sparse G D Y) : Y ⊆ X := by
  have k := a (Y \ X) sdiff_subset
  have l := difference n (show Y \ X ⊆ Y from sdiff_subset)
  rw [show Y \ (Y \ X) = X ∩ Y by ext; simp; tauto] at l
  have u : Nodes G D (X ∪ Y) := fun _ m => (mem_union.mp m).elim (h.nodes _) (n _)
  have e := score_super G D X Y
  exact (show Y ⊆ X ∪ Y from subset_union_right).trans
    (h.ge ⟨u,fun W w => (h.best _ w).trans (by omega)⟩)

theorem Inner.unique (h : Inner G D X) (a : Inner G D Y) : X = Y :=
  Subset.antisymm (a.ge h.toPeak) (h.ge a.toPeak)

theorem Peak.even (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V) (X : Finset (Finset V)) :
    score G Q X % 2 = 0 := by
  unfold score
  have := even_edges G (keep Q X)
  omega

theorem node_back [Fintype V] (m : Minimum G) (n : Node G (J.erase z) Q)
    (l : degIn G Q z ≤ 3) : Node G J Q := by
  obtain ⟨q,P,k,e⟩ := (BK9.F.Parts.node_iff m).mp n
  have no : z ∉ P := by
    intro t
    have a : Q ⊆ P := e ▸ inter_subset_left
    have miss : z ∉ Q := fun b => notMem_erase _ _ (n.1 b)
    have sub : Q \ anchors G Q z ⊆ Q \ BK9.F.Parts.keys G P := by
      intro i j
      obtain ⟨p,f⟩ := mem_sdiff.mp j
      exact mem_sdiff.mpr ⟨p,fun g => f (mem_anchors.mpr ⟨p,
        ((BK9.F.Parts.mem_keys.mp g).2 _ t (fun eq => miss (eq ▸ p)))⟩)⟩
    have := (card_le_card sub).trans (k.one m a (fun _ x _ y => q.isClique x y))
    have := card_sdiff_add_card_eq_card (show anchors G Q z ⊆ Q from filter_subset ..)
    have := q.card_eq
    unfold degIn at l
    omega
  refine (BK9.F.Parts.node_iff m).mpr ⟨q,P,k,?_⟩
  rw [← e]
  ext i
  simp only [mem_inter,mem_erase]
  exact ⟨fun ⟨p,j⟩ => ⟨p,fun eq => no (eq ▸ p),j⟩,fun ⟨p,_,j⟩ => ⟨p,j⟩⟩
end BK9.F.Credit

end

/-! ## Common -/

section
open Finset
namespace BK9.F.Credit
open Reverse K6Free
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D E J L Q P R A B : Finset V} {X Y Z W : Finset (Finset V)} {y z v : V}

structure Side (G : SimpleGraph V) [DecidableRel G.Adj] (J : Finset V) : Prop where
  bad : ¬ ColOn G J 5
  cap : ∀ i ∈ J, degIn G J i ≤ 6
  six : ∀ Q ⊆ J, ¬ G.IsNClique 6 Q

theorem Side.include [Fintype V] (a : Side G J) (m : Minimum G) (h : Inner G J X)
    (r : z ∈ removable G J 5) (n : Nodes G (J.erase z) Y) (w : Strict G (J.erase z) Y) :
    Y ⊆ X := by
  have low := (Anchor.omission m n w a.bad a.cap a.six r).2
  have k : Nodes G J Y := fun Q q => node_back m (n Q q)
    (((degIn_mono (Quota.cut_mem q) z).trans low).trans (by decide))
  refine h.contains k ?_
  intro W s
  rcases W.eq_empty_or_nonempty with rfl|e
  · simp [expense,e2,cut,links]
  have out : z ∉ cut Y := fun j => notMem_erase _ _ (n.sub j)
  have eq : keep J Y = insert z (keep (J.erase z) Y) := by
    have j := (mem_removable.mp r).1
    ext i
    by_cases same : i = z
    · simp [same,keep,out,j]
    simp [keep,same]
  have b := w W s e
  have cost := (degIn_mono (G := G) (Quota.cut_sub s) z).trans low
  unfold expense at *
  rw [eq,Anchor.extra G _ (show z ∉ keep (J.erase z) Y from fun t =>
    notMem_erase _ _ (sdiff_subset t))]
  have := even_edges G (cut W)
  omega

theorem Inner.bad (h : Inner G J X) (b : ¬ ColOn G J 5) (d : ∀ i ∈ J, degIn G J i ≤ 6) :
    ¬ ColOn G (keep J X) 5 := by
  intro ok
  have k := h.sparse.restore h.nodes (Subset.refl _) (fun _ j => d _ (h.nodes.sub j)) ok
  rw [keep,sdiff_union_of_subset h.nodes.sub] at k
  exact b k

theorem Inner.rem (h : Inner G J X) (b : ¬ ColOn G J 5) (d : ∀ i ∈ J, degIn G J i ≤ 6) :
    removable G J 5 = removable G (keep J X) 5 := by
  ext i
  rw [mem_removable,mem_removable]
  constructor
  · rintro ⟨m,u⟩
    have t : i ∈ keep J X := by
      by_contra n
      have s : keep J X ⊆ J.erase i := by
        intro j k
        exact mem_erase.mpr ⟨fun e => n (e ▸ k),sdiff_subset k⟩
      exact h.bad b d (u.mono s)
    exact ⟨t,u.mono (erase_subset_erase _ sdiff_subset)⟩
  rintro ⟨m,u⟩
  have ok := h.sparse.restore h.nodes (erase_subset ..) (fun _ j => d _ (h.nodes.sub j)) u
  refine ⟨sdiff_subset m,ok.mono ?_⟩
  intro j k
  obtain ⟨v,r⟩ := mem_erase.mp k
  by_cases t : j ∈ cut X
  · exact mem_union_right _ t
  exact mem_union_left _ (mem_erase.mpr ⟨v,mem_sdiff.mpr ⟨r,t⟩⟩)

theorem Inner.high (h : Inner G J X) (b : ¬ ColOn G J 5) (d : ∀ i ∈ J, degIn G J i ≤ 6)
    (k : z ∈ highs G (keep J X)) :
    z ∈ removable G J 5 ∧ degIn G J z = 6 ∧ degIn G (cut X) z = 0 := by
  obtain ⟨v,w,e⟩ := mem_highs.mp k
  have l := d _ (sdiff_subset v)
  have q := degIn_union (G := G) (show Disjoint (cut X) (keep J X) from disjoint_sdiff) z
  unfold keep at *
  rw [union_sdiff_of_subset h.nodes.sub] at q
  exact ⟨by rw [h.rem b d];exact mem_removable.mpr ⟨v,w⟩,by omega,by omega⟩
end BK9.F.Credit

end

/-! ## Hold -/

section
/- Score comparisons from the verified Swap, Unique and Ordinary modules.
Use Parts and C001 in place of the five-overlap condition. -/
open Finset
namespace BK9.F.Credit
open Reverse K6Free
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D E J L Q P R A B : Finset V} {X Y Z W : Finset (Finset V)} {y z v : V}
theorem erase_score (hy : y ∈ J) (m : y ∉ cut X) :
    score G (J.erase y) X + 2 * degIn G (keep J X) y = score G J X := by
  have e := e2_erase (G := G) (show y ∈ keep J X from mem_sdiff.mpr ⟨hy,m⟩)
  have eq : (keep J X).erase y = keep (J.erase y) X := by ext; simp [keep,and_assoc]
  rw [eq] at e
  unfold score
  omega

variable [Fintype V]

theorem Best.preserves (b : Best G (J.erase y) X) (hy : y ∈ J) (hz : z ∈ J)
    (d : degIn G J y ≤ 6) (f : degIn G J z = 6)
    (s : MaxSplit G (J.erase z)) (a : Minimum G) (n : Marks G (J.erase z) Y)
    (m : y ∉ cut Y) (h : degIn G (cut Y) z = 0) :
    Best G (J.erase z) X ∧ degIn G J y = 6 ∧ degIn G (cut X) y = 0 ∧ degIn G (cut X) z = 0 := by
  have r : Nodes G J Y := fun _ q => node_back a (n.nodes _ q)
    ((degIn_mono (Quota.cut_mem q) z).trans (by omega))
  have k := b.marks.best Y (r.lower m)
  have u := b.minScore _ _ s n
  have t := erase_score (G := G) hy m
  have v := erase_score (G := G) hz (X := Y) (fun g => (mem_erase.mp (n.nodes.sub g)).1 rfl)
  have p (x : V) : degIn G J x = degIn G (cut Y) x + degIn G (keep J Y) x := by
    unfold keep
    rw [← degIn_union disjoint_sdiff,union_sdiff_of_subset r.sub]
  have := p y
  have := p z
  have e : score G (J.erase z) Y = score G (J.erase y) X := by omega
  have eq : score G (J.erase y) Y = score G (J.erase y) X := by omega
  have l := b.marks.le (show Peak G (J.erase y) Y from
    ⟨r.lower m,fun W w => (b.marks.best _ w).trans eq.ge⟩)
  have w := b.minKeep _ _ s n e
  have c := n.nodes.size
  have g := b.marks.nodes.size
  rw [card_erase_of_mem hz] at c
  rw [card_erase_of_mem hy] at g
  have eqXY := eq_of_subset_of_card_le l (by omega)
  subst Y
  exact ⟨b.change s n e (by omega),by omega,by omega,h⟩

theorem Best.charge (g : Minimum G) (m : Best G (J.erase y) X)
    (h : y ∈ removable G (J.erase y)ᶜ 3)
    (d : degIn G J y = 6) : degIn G (J.erase y)ᶜ y = 3 := by
  have := (m.split.1.feasible h).degIn_add_le.trans (g.degree_le y)
  rw [degIn_erase_self,degIn_erase_self] at this
  have := m.split.1.degree g h
  omega

omit [Fintype V] in
theorem cores (a : G.IsNClique 6 A) (b : G.IsNClique 6 B)
    (sa : A ⊆ J) (sb : B ⊆ J) (ne : A ≠ B) (bad : ¬ ColOn G J 5)
    (hy : y ∈ removable G J 5) (d : ∀ v ∈ J, degIn G J v ≤ 6) :
    5 ≤ (A ∩ B).card ∧ y ∈ A ∩ B ∧ A ∩ B ⊆ removable G J 5 ∧
      ∀ v ∈ A ∩ B, degIn G J v = 6 ∧ anchors G J v ⊆ A ∪ B := by
  have ya := hits_all sa a hy
  have yb := hits_all sb b hy
  have l : 5 ≤ (A ∩ B).card := by
    have s : (A ∪ B).erase y ⊆ anchors G J y := by
      intro v m
      obtain ⟨n,u⟩ := mem_erase.mp m
      exact mem_anchors.mpr ⟨union_subset sa sb u,(mem_union.mp u).elim
        (fun e => a.isClique ya e n.symm) (fun e => b.isClique yb e n.symm)⟩
    have := (card_le_card s).trans (d y (sa ya))
    have := card_erase_add_one (mem_union_left B ya)
    have := card_union_add_card_inter A B
    have := a.card_eq
    have := b.card_eq
    omega
  have cap := six_removable bad hy (d _ (mem_removable.mp hy).1) sa a
  have notsub : ¬ A ⊆ B := fun h => ne (eq_of_subset_of_card_le h (by rw [a.card_eq,b.card_eq]))
  obtain ⟨x,xa,xb⟩ := not_subset.mp notsub
  have xn : x ∈ A \ removable G J 5 :=
    mem_sdiff.mpr ⟨xa,fun h => xb (hits_all sb b h)⟩
  refine ⟨l,mem_inter.mpr ⟨ya,yb⟩,?_,?_⟩
  · intro v hv
    obtain ⟨va,vb⟩ := mem_inter.mp hv
    by_contra no
    exact xb ((card_le_one.mp cap _ (mem_sdiff.mpr ⟨va,no⟩) _ xn) ▸ vb)
  intro v hv
  obtain ⟨va,vb⟩ := mem_inter.mp hv
  have sub : (A ∪ B).erase v ⊆ anchors G J v := by
    intro u hu
    obtain ⟨h,hm⟩ := mem_erase.mp hu
    exact mem_anchors.mpr ⟨union_subset sa sb hm,(mem_union.mp hm).elim
      (fun e => a.isClique va e h.symm) (fun e => b.isClique vb e h.symm)⟩
  have lt : 6 ≤ ((A ∪ B).erase v).card := by
    rw [card_erase_of_mem (mem_union_left B va)]
    have := six_size a b ne
    omega
  have hi := d _ (sa va)
  have eq := eq_of_subset_of_card_le sub (hi.trans lt)
  exact ⟨hi.antisymm (lt.trans (card_le_card sub)),eq ▸ erase_subset ..⟩

omit [Fintype V] [DecidableRel G.Adj] in
theorem clear_multi (ov : Reverse.Parts G) (a : G.IsNClique 6 A) (b : G.IsNClique 6 B)
    (sa : A ⊆ J) (sb : B ⊆ J) (ne : A ≠ B) (hz : z ∈ A ∩ B)
    (n : Nodes G (J.erase z) X) : Disjoint (A ∪ B) (cut X) := by
  obtain ⟨za,zb⟩ := mem_inter.mp hz
  apply disjoint_left.mpr
  intro v hv h
  obtain ⟨Q,q,vq⟩ := mem_biUnion.mp h
  obtain ⟨_,cq,K,k,u,t⟩ := n _ q
  have ab : Hit A B := fun e => disjoint_left.mp e za zb
  have ak : Hit A K := by
    rcases mem_union.mp hv with h|h
    · exact fun e => disjoint_left.mp e h (u vq)
    exact ov A B K a b k ab (fun e => disjoint_left.mp e h (u vq))
  have bk := ov B A K b a k (fun e => ab e.symm) ak
  have s : (A ∪ B).erase z ⊆ Q := by
    intro w hw
    obtain ⟨wz,m⟩ := mem_erase.mp hw
    have e := mem_erase.mpr ⟨wz,union_subset sa sb m⟩
    exact (mem_union.mp m).elim (fun p => t A a ak (mem_inter.mpr ⟨p,e⟩))
      (fun p => t B b bk (mem_inter.mpr ⟨p,e⟩))
  have := card_le_card s
  rw [cq.card_eq,card_erase_of_mem (mem_union_left B za)] at this
  have := six_size a b ne
  omega

theorem multi_swap (ov : Minimum G) (a : G.IsNClique 6 A) (b : G.IsNClique 6 B)
    (sa : A ⊆ J) (sb : B ⊆ J) (ne : A ≠ B) (bad : ¬ ColOn G J 5)
    (hy : y ∈ J) (h : y ∈ removable G (J.erase y)ᶜ 3)
    (d : ∀ v ∈ J, degIn G J v ≤ 6) (m : Best G (J.erase y) X) :
    5 ≤ (A ∩ B).card ∧ y ∈ A ∩ B ∧ ∀ z ∈ A ∩ B,
      Best G (J.erase z) X ∧ degIn G J z = 6 ∧ degIn G (cut X) z = 0 := by
  obtain ⟨l,yi,t,p⟩ := cores a b sa sb ne bad (mem_removable.mpr ⟨hy,m.split.1.1⟩) d
  refine ⟨l,yi,fun v hv => ?_⟩
  obtain ⟨Y,n⟩ := marks_exists G (J.erase v)
  have dj := clear_multi (BK9.F.Parts.connected ov) a b sa sb ne hv n.nodes
  obtain ⟨e,u⟩ := p _ hv
  have h0 := miss_deg (G := G) (A := cut Y) (z := v) (fun w hw g =>
    disjoint_right.mp dj hw (u (mem_anchors.mpr ⟨(mem_erase.mp (n.nodes.sub hw)).2,g⟩)))
  have swap := full_swap m.split hy h v (t hv)
  have res := m.preserves hy (sa (mem_inter.mp hv).1) (d _ hy) e swap ov n
    (disjoint_left.mp dj (mem_union_left _ (mem_inter.mp yi).1)) h0
  exact ⟨res.1,e,res.2.2.2⟩
end BK9.F.Credit

end

/-! ## Handoff -/

section
open Finset
namespace BK9.F.Credit
open Reverse K6Free
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D E J L Q P R A B : Finset V} {X Y Z W : Finset (Finset V)} {y z v : V}

theorem Side.project (a : Side G J) (h : Inner G J X) (r : z ∈ removable G J 5) :
    Projected G (keep J X) := by
  rw [h.rem a.bad a.cap] at r
  exact ⟨h.bad a.bad a.cap,⟨z,r⟩,fun i u =>
    (degIn_mono sdiff_subset i).trans (a.cap _ (sdiff_subset (mem_removable.mp u).1)),
    fun Q s => a.six Q (s.trans sdiff_subset)⟩

theorem high_count (k : Projected G L) : 3 ≤ (highs G L).card := by
  have fork : ∃ x ∈ highs G L, 2 ≤ degIn G (highs G L) x := by
    by_contra! h
    obtain ⟨Q,s,c⟩ := matchingTheorem_of_hyper (G := G) Hyper.hyperMatching L k.bad k.hole k.deg
      (fun v hv => Nat.le_of_lt_succ (h v hv))
    exact k.free Q s c
  obtain ⟨x,hx,d⟩ := fork
  have s : anchors G (highs G L) x ⊆ (highs G L).erase x :=
    fun _ h => mem_erase_of_mem_anchors h
  have := d.trans (card_le_card s)
  have := card_erase_add_one hx
  omega

theorem common_swap [Fintype V] (a : Side G J) (m : Minimum G) (k : Inner G J Z)
    (b : Best G (J.erase y) X) (j : y ∈ J) (r : y ∈ removable G (J.erase y)ᶜ 3)
    (p : z ∈ highs G (keep J Z)) :
    Best G (J.erase z) X ∧ degIn G J y = 6 ∧ degIn G (cut X) y = 0 ∧ degIn G (cut X) z = 0 := by
  obtain ⟨Y,n⟩ := marks_exists G (J.erase z)
  obtain ⟨w,e,f⟩ := k.high a.bad a.cap p
  have sub := Quota.cut_sub (a.include m k w n.nodes n.sparse)
  have yrem : y ∈ removable G J 5 := mem_removable.mpr ⟨j,b.split.1.1⟩
  rw [k.rem a.bad a.cap] at yrem
  exact b.preserves j (mem_removable.mp w).1 (a.cap _ j) e
    (full_swap b.split j r _ w) m n (fun u => (mem_sdiff.mp (mem_removable.mp yrem).1).2 (sub u))
    (Nat.eq_zero_of_le_zero ((degIn_mono sub z).trans f.le))

theorem ordinary [Fintype V] (a : Side G J) (m : Minimum G) (k : Inner G J Z)
    (b : Best G (J.erase y) X) (j : y ∈ J) (r : y ∈ removable G (J.erase y)ᶜ 3) :
    Projected G (keep J Z) ∧ 3 ≤ (highs G (keep J Z)).card ∧
    degIn G J y = 6 ∧ degIn G (J.erase y)ᶜ y = 3 ∧ degIn G (cut X) y = 0 ∧
    ∀ z ∈ highs G (keep J Z), Best G (J.erase z) X ∧ degIn G J z = 6 ∧ degIn G (cut X) z = 0 := by
  have p := a.project k (mem_removable.mpr ⟨j,b.split.1.1⟩)
  have n := high_count p
  obtain ⟨v,f⟩ := card_pos.mp (show 0 < (highs G (keep J Z)).card by omega)
  obtain ⟨_,t,h,_⟩ := common_swap a m k b j r f
  refine ⟨p,n,t,b.charge m r t,h,fun z u => ?_⟩
  obtain ⟨w,_,_,l⟩ := common_swap a m k b j r u
  exact ⟨w,(k.high a.bad a.cap u).2.1,l⟩
end BK9.F.Credit

end

/-! ## Discriminate -/

section
open Finset
namespace BK9.F.Credit
open Reverse K6Free
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D E J L Q P R A B : Finset V} {X Y Z W : Finset (Finset V)} {y z v : V}

open Quota
variable {x : V}

theorem star_price (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V)
    (d : Disjoint (cut Y) D) (n : x ∉ D) :
    expense (star G x {y}) D Y ≤ expense G D Y + 2 := by
  have up := star_cost G (cut Y ∪ D) {y} x (fun _ => ∅)
  simp only [load,card_empty,sum_const_zero,mul_zero,add_zero,
    edges_join _ d] at up
  have e : e2 (star G x {y}) D = e2 G D := by
    apply sum_congr rfl
    intro i m
    have k : i ≠ x := fun eq => n (eq ▸ m)
    apply congrArg Finset.card
    ext j
    simp only [mem_anchors]
    exact ⟨fun ⟨jm,t⟩ => ⟨jm,t.resolve_right (fun z => z.2.elim (fun l => k l.1)
      (fun l => n (l.1 ▸ jm)))⟩,fun ⟨jm,t⟩ => ⟨jm,.inl t⟩⟩
  have := card_le_card (show (cut Y ∪ D) ∩ {y} ⊆ {y} from inter_subset_right)
  rw [card_singleton] at this
  unfold expense
  split at up <;> omega

theorem Marks.separate (m : Marks G D X) (hc : ColOn G (keep D X) 5)
    (cap : ∀ i ∈ D, degIn G D i ≤ 6) (hx : x ∈ cut X) (hy : y ∈ D) (hne : x ≠ y)
    (dx : degIn G D x ≤ 5) (dy : degIn G D y ≤ 5) :
    ∃ c : V → ℕ, (∀ a ∈ D, c a < 5) ∧
      (∀ a ∈ D, ∀ b ∈ D, G.Adj a b → c a ≠ c b) ∧ c x ≠ c y := by
  let H := star G x {y}
  have sub := m.nodes.sub
  have off : x ∉ keep D X := fun k => (mem_sdiff.mp k).2 hx
  have grp : Groups H 5 X := by
    refine ⟨m.nodes.disj,fun P p => ?_⟩
    have f := (m.nodes _ p).2.1
    exact ⟨fun _ u _ v n => .inl (f.isClique u v n),f.card_eq⟩
  have high (i) (k : i ∈ cut X) : degIn H (cut X ∪ keep D X) i ≤ 5+1 := by
    rw [keep,union_sdiff_of_subset sub]
    have b := star_degree G D {y} x i
    have u := card_le_card (show D ∩ {y} ⊆ {y} from inter_subset_right)
    rw [card_singleton] at u
    simp only [mem_singleton] at b
    have := cap _ (sub k)
    unfold H
    split_ifs at b <;> first | omega | grind
  have pay : restoreCost H (keep D X) 5 X := by
    intro Y s
    rcases Y.eq_empty_or_nonempty with rfl|k
    · simp [expense,e2,links,cut]
    have := m.sparse _ s k
    have := card_pos.mpr k
    exact (star_price G x y (keep_disjoint _ s).symm off).trans (by simp only [rate];omega)
  obtain ⟨c,r,s⟩ := hc
  have cs (i) (u : i ∈ keep D X) (j) (v : j ∈ keep D X) (e : H.Adj i j) : c i ≠ c j :=
    s _ u _ v (e.resolve_right fun t => t.2.elim (fun l => off (l.1 ▸ u)) (fun l => off (l.1 ▸ v)))
  obtain ⟨f,_,p,a⟩ := restore_fixed grp (.inr rfl) disjoint_sdiff high pay c r cs
  rw [sdiff_union_of_subset sub] at p a
  exact ⟨f,p,fun _ i _ j e => a _ i _ j (.inl e),
    a _ (sub hx) _ hy (.inr ⟨hne,.inl ⟨rfl,mem_singleton_self _⟩⟩)⟩
end BK9.F.Credit

end

/-! ## SoleRow -/

section
/- Adapted from the verified Reverse.Six, Trace, Essential, Releases and Unique.
The score credit is doubled to 26 per node. -/
open Finset
namespace BK9.F.Credit
open Reverse K6Free
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D E J L Q P R A B : Finset V} {X Y Z W : Finset (Finset V)} {y z v : V}
variable {x r : V}
theorem links_retained (h : UniqueSix G J Q) (m : Marks G (J \ Q) X)
    (hr : r ∈ Q) (hn : r ∉ removable G J 5) (hp : y ∈ Q.erase r) :
    ∃ a ∈ keep (J \ Q) X, G.Adj y a := by
  obtain ⟨d,c,a⟩ := h.col
  obtain ⟨_,f⟩ := h.fail hr hn c a
  obtain ⟨u,hu⟩ := (f y hp).1
  obtain ⟨ho,he⟩ := mem_anchors.mp hu
  by_cases hcut : u ∈ cut X
  · obtain ⟨b,hb,hbu⟩ := h.other_endpoint hr ho
    obtain ⟨v,hv⟩ := (f b hb).1
    have ne : u ≠ v := by rintro rfl; exact hbu (mem_anchors.mp hv).2
    have room (z) (k : z ∈ Q.erase r) (x) (xm : x ∈ anchors G (J \ Q) z) :
        degIn G (J \ Q) x ≤ 5 := by
      have d := h.delta _ (mem_sdiff.mp (mem_anchors.mp xm).1).1
      have a := degIn_union (G := G) (show Disjoint Q (J \ Q) from disjoint_sdiff) x
      rw [union_sdiff_of_subset h.sub] at a
      have low : 0 < degIn G Q x := card_pos.mpr
        ⟨z,mem_anchors.mpr ⟨(mem_erase.mp k).2,(mem_anchors.mp xm).2.symm⟩⟩
      omega
    obtain ⟨g,g1,g2,ng⟩ := m.separate (h.col.mono sdiff_subset)
      (fun _ w => (degIn_mono sdiff_subset _).trans (h.delta _ (mem_sdiff.mp w).1))
      hcut (mem_anchors.mp hv).1 ne (room _ hp _ hu) (room _ hb _ hv)
    obtain ⟨_,h'⟩ := h.fail hr hn g1 g2
    exact (ng (((h' y hp).2 u hu).trans ((h' b hb).2 v hv).symm)).elim
  · exact ⟨u,mem_sdiff.mpr ⟨ho,hcut⟩,he⟩

theorem five_links (h : UniqueSix G J Q) (m : Marks G (J \ Q) X)
    (hr : r ∈ Q) (hn : r ∉ removable G J 5) : 5 ≤ links G Q (keep (J \ Q) X) := by
  have hc : (Q.erase r).card = 5 := by
    have := card_erase_add_one hr
    have := h.six.card_eq
    omega
  calc
    5 = ∑ _p ∈ Q.erase r, 1 := by simp [hc]
    _ ≤ links G (Q.erase r) (keep (J \ Q) X) :=
      sum_le_sum (fun _ hp => degIn_pos_iff.mpr (links_retained h m hr hn hp))
    _ ≤ _ := links_mono G (erase_subset ..) Subset.rfl

end BK9.F.Credit

end

/-! ## Vote -/

section
/- Adapted from the verified Reverse.Six, Trace, Essential, Releases and Unique.
The score credit is doubled to 26 per node. -/
open Finset
namespace BK9.F.Credit
open Reverse K6Free
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D E J L Q P R A B : Finset V} {X Y Z W : Finset (Finset V)} {y z v : V}
variable {x r : V}
structure Whole (G : SimpleGraph V) [DecidableRel G.Adj] (J Q : Finset V) : Prop
    extends UniqueSix G J Q where
  parts : Reverse.Parts G
  trace : ∀ K, G.IsNClique 6 K → Hit K Q → K ∩ J ⊆ Q

namespace Whole

theorem own (a : Whole G J Q) (hr : r ∈ Q) : Node G (J.erase r) (Q.erase r) := by
  refine ⟨erase_subset_erase _ a.sub,unique_minus a.six hr,Q,a.six,erase_subset ..,?_⟩
  intro L hL h v hv
  obtain ⟨hl,he⟩ := mem_inter.mp hv
  exact mem_erase.mpr ⟨(mem_erase.mp he).1,a.trace _ hL h
    (mem_inter.mpr ⟨hl,(mem_erase.mp he).2⟩)⟩

theorem lift (a : Whole G J Q) (s : J \ Q ⊆ L) (t : L ⊆ J)
    (n : Node G (J \ Q) P) : Node G L P := by
  obtain ⟨p,h5,K,k,i,u⟩ := n
  refine ⟨p.trans s,h5,K,k,i,fun R c d v hv => ?_⟩
  obtain ⟨b,hb⟩ := mem_inter.mp hv
  apply u _ c d
  refine mem_inter.mpr ⟨b,mem_sdiff.mpr ⟨t hb,?_⟩⟩
  intro vq
  have j : Hit K Q := a.parts K R Q k c a.six
    (fun he => d he.symm) (fun he => disjoint_left.mp he b vq)
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < P.card from by rw [h5.card_eq]; decide)
  exact (mem_sdiff.mp (p hw)).2
    (a.trace _ k j (mem_inter.mpr ⟨i hw,(mem_sdiff.mp (p hw)).1⟩))

theorem off (a : Whole G J Q) (s : J \ Q ⊆ L) (t : L ⊆ J)
    (n : Node G L P) (ne : L ∩ Q ≠ P) : Node G (J \ Q) P := by
  obtain ⟨p,h5,K,k,i,u⟩ := n
  have hd : Disjoint K Q := by
    by_contra hh
    apply ne
    apply Subset.antisymm
    · rw [inter_comm]; exact u Q a.six (fun h => hh h.symm)
    · exact subset_inter p ((subset_inter i (p.trans t)).trans (a.trace K k hh))
  refine ⟨fun v hv => mem_sdiff.mpr ⟨t (p hv),disjoint_left.mp hd (i hv)⟩,
    h5,K,k,i,fun R c d => ?_⟩
  exact (inter_subset_inter Subset.rfl s).trans (u R c d)

theorem at_full (a : Whole G J Q) : Nodes G J X ↔ Nodes G (J \ Q) X := by
  constructor
  · intro n P hp
    apply a.off sdiff_subset Subset.rfl (n P hp)
    rw [inter_eq_right.mpr a.sub]
    intro eq
    have h := (n P hp).2.1.card_eq
    rw [← eq,a.six.card_eq] at h
    contradiction
  · exact fun n P hp => a.lift sdiff_subset Subset.rfl (n P hp)

theorem subErase (hr : r ∈ Q) : J \ Q ⊆ J.erase r := by
  intro v hv
  exact mem_erase.mpr ⟨by rintro rfl; exact (mem_sdiff.mp hv).2 hr,(mem_sdiff.mp hv).1⟩

theorem at_erase (a : Whole G J Q) (hr : r ∈ Q) (n : Nodes G (J.erase r) X)
    (hne : Q.erase r ∉ X) : Nodes G (J \ Q) X := by
  intro P hp
  apply a.off (subErase hr) (erase_subset ..) (n _ hp)
  have eq : J.erase r ∩ Q = Q.erase r := by ext; simp; have := a.sub; grind
  rw [eq]
  rintro rfl
  exact hne hp

theorem extend (a : Whole G J Q) (hr : r ∈ Q) (n : Nodes G (J \ Q) X) :
    Nodes G (J.erase r) X :=
  fun P h => a.lift (subErase hr) (erase_subset ..) (n P h)

theorem fresh (hr : r ∈ Q) (n : Nodes G (J \ Q) X) (a : Whole G J Q) :
    Q.erase r ∉ X := by
  intro hm
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (Q.erase r).card by
    rw [(unique_minus a.six hr).card_eq]; decide)
  exact (mem_sdiff.mp ((n _ hm).1 hv)).2 (mem_erase.mp hv).2

theorem add (a : Whole G J Q) (hr : r ∈ Q) (n : Nodes G (J \ Q) X) :
    Nodes G (J.erase r) (insert (Q.erase r) X) := by
  intro P h
  rcases mem_insert.mp h with rfl | hp
  · exact a.own hr
  exact a.extend hr n P hp

theorem deleted (J Q : Finset V) (r : V) (X : Finset (Finset V)) (hr : r ∈ Q) :
    keep (J.erase r) (insert (Q.erase r) X) = keep (J \ Q) X := by
  ext v
  simp only [keep,cut,biUnion_insert,id,mem_sdiff,mem_erase,mem_union]
  grind

theorem deleteScore (a : Whole G J Q) (hr : r ∈ Q) (n : Nodes G (J \ Q) X) :
    score G (J.erase r) (insert (Q.erase r) X) = score G (J \ Q) X + 26 := by
  unfold score
  rw [deleted _ _ _ _ hr,card_insert_of_notMem (a.fresh hr n)]
  omega

theorem kept (a : Whole G J Q) (n : Nodes G (J \ Q) X) :
    keep J X = Q ∪ keep (J \ Q) X := by
  ext v
  have := a.sub
  have := n.sub
  simp only [keep,mem_union,mem_sdiff]
  grind

theorem fullScore (a : Whole G J Q) (n : Nodes G (J \ Q) X) :
    score G J X = score G (J \ Q) X + 30 + 2 * links G Q (keep (J \ Q) X) := by
  have e : e2 G Q = 30 := by
    calc
      _ = ∑ _v ∈ Q, 5 := sum_congr rfl fun v h => by have := clique_deg a.six h; omega
      _ = _ := by simp [a.six.card_eq]
  have dj : Disjoint Q (keep (J \ Q) X) :=
    disjoint_left.mpr fun _ h g => (mem_sdiff.mp (mem_sdiff.mp g).1).2 h
  unfold score
  rw [a.kept n,edges_join G dj,e]
  omega

theorem retainScore (a : Whole G J Q) (hr : r ∈ Q) (n : Nodes G (J \ Q) X) :
    score G (J.erase r) X + 10 + 2 * degIn G (keep (J \ Q) X) r = score G J X := by
  have dj : Disjoint Q (keep (J \ Q) X) :=
    disjoint_left.mpr fun _ h g => (mem_sdiff.mp (mem_sdiff.mp g).1).2 h
  have h : r ∈ keep J X := by rw [a.kept n]; exact mem_union_left _ hr
  have e := e2_erase (G := G) h
  have eq : (keep J X).erase r = keep (J.erase r) X := by ext; simp [keep,and_assoc]
  rw [eq,show degIn G (keep J X) r = 5 + degIn G (keep (J \ Q) X) r by
    rw [a.kept n,degIn_union dj]; have := clique_deg a.six hr; omega] at e
  unfold score
  omega

end Whole

end BK9.F.Credit

end

/-! ## Heavy -/

section
/- Adapted from the verified Reverse.Six, Trace, Essential, Releases and Unique.
The score credit is doubled to 26 per node. -/
open Finset
namespace BK9.F.Credit
open Reverse K6Free
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D E J L Q P R A B : Finset V} {X Y Z W : Finset (Finset V)} {y z v : V}
variable {x r : V}
namespace Whole

theorem essential_link (a : Whole G J Q) (hr : r ∈ essential G J Q X) :
    degIn G (keep (J \ Q) X) r = 1 := by
  obtain ⟨h,t⟩ := mem_essential.mp hr
  exact Nat.le_antisymm ((degIn_mono sdiff_subset r).trans (a.cap h)) t

theorem essential_count (a : Whole G J Q) (o : Peak G (J \ Q) Z) (n : Nodes G (J \ Q) X) :
    score G J X ≤ score G (J \ Q) Z + 30 + 2 * (essential G J Q X).card := by
  rw [a.fullScore n]
  have eq : links G Q (keep (J \ Q) X) = (essential G J Q X).card := by
    unfold links essential
    rw [card_filter]
    refine sum_congr rfl fun u hu => ?_
    have h := (degIn_mono (G := G) (show keep (J \ Q) X ⊆ J \ Q from sdiff_subset) u).trans (a.cap hu)
    split <;> omega
  rw [eq]
  have := o.best _ n
  omega

/-- In the non-removable case all five other members have exterior
links to the largest A-optimum. Thus B ≥ A+3 in undoubled units. -/
theorem heavy (a : Whole G J Q) (o : Marks G (J \ Q) Z) (b : Peak G J X)
    (hr : r ∈ Q) (hn : r ∉ removable G J 5) : score G (J \ Q) Z + 40 ≤ score G J X := by
  have h := b.best _ (a.at_full.mpr o.nodes)
  rw [a.fullScore o.nodes] at h
  have := five_links a.toUniqueSix o hr hn
  omega

theorem all_omit (a : Whole G J Q) (o : Marks G (J \ Q) Z) (b : Peak G J X)
    (lt : score G J X < score G (J \ Q) Z + 40) : Q ⊆ removable G J 5 :=
  fun _ hr => Classical.byContradiction fun hn => lt.not_ge (a.heavy o b hr hn)

theorem many (a : Whole G J Q) (o : Marks G (J \ Q) Z) (b : Peak G J X)
    (hn : ¬ ColOn G J 5) (hy : y ∈ removable G J 5)
    (gt : score G (J \ Q) Z + 36 < score G J X) :
    4 ≤ (essential G J Q X ∩ removable G J 5).card := by
  have p := a.essential_count o.toPeak (a.at_full.mp b.nodes)
  by_cases lt : score G J X < score G (J \ Q) Z + 40
  · have s : essential G J Q X ⊆ removable G J 5 :=
      (filter_subset ..).trans (a.all_omit o b lt)
    rw [inter_eq_left.mpr s]; omega
  · have e := six_removable hn hy (a.delta _ (mem_removable.mp hy).1) a.sub a.six
    have := (card_le_card (sdiff_subset_sdiff (show essential G J Q X ⊆ Q from
      filter_subset ..) (Subset.rfl (s := removable G J 5)))).trans e
    have := card_sdiff_add_card_inter (essential G J Q X) (removable G J 5)
    omega

theorem essential_on_peak (a : Whole G J Q) (b : Inner G J X) (hr : r ∈ essential G J Q X)
    (p : Peak G J Y) :
    score G (J.erase r) Y + 12 = score G J X := by
  obtain ⟨h,t⟩ := mem_essential.mp hr
  have hy : r ∈ essential G J Q Y :=
    mem_essential.mpr ⟨h,t.trans_le (degIn_mono (keep_anti _ (b.ge p)) _)⟩
  have e := a.retainScore h (a.at_full.mp p.nodes)
  rw [a.essential_link hy,p.eq b.toPeak] at e
  omega

theorem essential_upper (a : Whole G J Q) (b : Inner G J X) (hr : r ∈ essential G J Q X)
    (n : Nodes G (J \ Q) Y) :
    score G (J.erase r) Y + 12 ≤ score G J X := by
  by_cases eq : score G J X = score G J Y
  · exact (a.essential_on_peak b hr (show Peak G J Y from
      ⟨a.at_full.mpr n,fun T h => (b.best _ h).trans eq.le⟩)).le
  have := b.best _ (a.at_full.mpr n)
  have := a.retainScore (mem_essential.mp hr).1 n
  have := Peak.even G J X
  have := Peak.even G J Y
  omega

theorem cases_nodes (a : Whole G J Q) (hr : r ∈ Q) (n : Nodes G (J.erase r) W) :
    Nodes G (J \ Q) W ∨ ∃ T, Nodes G (J \ Q) T ∧ W = insert (Q.erase r) T := by
  by_cases h : Q.erase r ∈ W
  · exact Or.inr ⟨W.erase (Q.erase r),a.at_erase hr (n.mono (erase_subset ..))
      (notMem_erase _ _), (insert_erase h).symm⟩
  exact Or.inl (a.at_erase hr n h)

/-- When B>A an essential omission retains the five-clique,
with exactly the markings of the largest B-optimum. -/
theorem retain (a : Whole G J Q) (o : Marks G (J \ Q) Z)
    (b : Inner G J X) (p : Marks G J Y)
    (gt : score G (J \ Q) Z + 36 < score G J X) (hr : r ∈ essential G J Q X) :
    Marks G (J.erase r) Y := by
  have h := (mem_essential.mp hr).1
  have cap : ∀ W, Nodes G (J.erase r) W → score G (J.erase r) W + 12 ≤ score G J X := by
    intro W n
    rcases a.cases_nodes h n with nw|⟨T,nt,rfl⟩
    · exact a.essential_upper b hr nw
    rw [a.deleteScore h nt]
    have := o.best _ nt
    have := Peak.even G J X
    have := Peak.even G (J \ Q) Z
    omega
  have e := a.essential_on_peak b hr p.toPeak
  have peak : Peak G (J.erase r) Y :=
    ⟨a.extend h (a.at_full.mp p.nodes),fun W n => by have := cap W n; omega⟩
  refine ⟨peak,fun W pw => ?_⟩
  have sub := p.le b.toPeak
  have g : r ∈ essential G J Q Y := mem_essential.mpr
    ⟨h,(mem_essential.mp hr).2.trans_le (degIn_mono (keep_anti _ sub) _)⟩
  let T := Y ∩ W
  have tp : Peak G (J.erase r) T := (peak.lattice pw).1
  have j : T ⊆ Y := inter_subset_left
  have hT := (a.at_full.mp p.nodes).mono j
  have htr := a.essential_link (X := T) (r := r) (mem_essential.mpr
    ⟨h,(mem_essential.mp g).2.trans_le (degIn_mono (keep_anti _ j) _)⟩)
  have te := a.retainScore h hT
  have := tp.eq peak
  have pp : Peak G J T :=
    ⟨a.at_full.mpr hT,fun A n => by have := b.best _ n; omega⟩
  exact (p.few T pp).trans (card_le_card inter_subset_right)

end Whole

end BK9.F.Credit

end

/-! ## Tie -/

section
/- Adapted from the verified Reverse.Six, Trace, Essential, Releases and Unique.
The score credit is doubled to 26 per node. -/
open Finset
namespace BK9.F.Credit
open Reverse K6Free
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D E J L Q P R A B : Finset V} {X Y Z W : Finset (Finset V)} {y z v : V}
variable {x r : V}
namespace Whole

theorem drop (a : Whole G J Q) (o : Marks G (J \ Q) Z) (b : Inner G J X)
    (hr : r ∈ Q) (le : score G J X ≤ score G (J \ Q) Z + 36)
    (ok : score G J X < score G (J \ Q) Z + 36 ∨ r ∈ essential G J Q X) :
    Marks G (J.erase r) (insert (Q.erase r) Z) := by
  have low : ∀ W, Nodes G (J \ Q) W →
      score G (J.erase r) W < score G (J \ Q) Z + 26 := by
    intro T h
    rcases ok with lt|e
    · have := b.best _ (a.at_full.mpr h)
      have := a.retainScore hr h
      omega
    · have := a.essential_upper b e h
      omega
  have eq := a.deleteScore hr o.nodes
  have p : Peak G (J.erase r) (insert (Q.erase r) Z) := by
    refine ⟨a.add hr o.nodes,fun W n => ?_⟩
    rcases a.cases_nodes hr n with w|⟨T,t,rfl⟩
    · have := low _ w; omega
    rw [a.deleteScore hr t,eq]
    exact Nat.add_le_add_right (o.best _ t) _
  refine ⟨p,fun W w => ?_⟩
  have := w.eq p
  rcases a.cases_nodes hr w.nodes with h|⟨T,t,rfl⟩
  · have := low _ h; omega
  have et := a.deleteScore hr t
  have tp : Peak G (J \ Q) T := ⟨t,fun R n => by have := o.best R n; omega⟩
  rw [card_insert_of_notMem (a.fresh hr o.nodes),card_insert_of_notMem (a.fresh hr t)]
  exact Nat.succ_le_succ (o.few T tp)

/-- At the equal scores, a nonessential omission admits a retained
maximiser. Hence its largest optimum cannot delete the five-clique. -/
theorem retain_tie (a : Whole G J Q) (o : Marks G (J \ Q) Z) (b : Inner G J X)
    (hr : r ∈ Q) (eq : score G J X = score G (J \ Q) Z + 36)
    (hn : r ∉ essential G J Q X) :
    Peak G (J.erase r) X ∧ Peak G (J.erase r) (insert (Q.erase r) Z) := by
  have nx := a.at_full.mp b.nodes
  have h : degIn G (keep (J \ Q) X) r = 0 := by
    by_contra! ne
    exact hn (mem_essential.mpr ⟨hr, Nat.pos_of_ne_zero ne⟩)
  have e := a.retainScore hr nx
  rw [h] at e
  have k := a.deleteScore hr o.nodes
  have p : Peak G (J.erase r) X := by
    refine ⟨a.extend hr nx,fun W w => ?_⟩
    rcases a.cases_nodes hr w with n|⟨T,t,rfl⟩
    · have := b.best _ (a.at_full.mpr n)
      have := a.retainScore hr n
      omega
    rw [a.deleteScore hr t]
    have := o.best _ t
    omega
  exact ⟨p,a.add hr o.nodes,fun T t => by have := p.best _ t; omega⟩

theorem keep_lt (a : Whole G J Q) (o : Marks G (J \ Q) Z) (b : Inner G J X)
    (hr : r ∈ Q) (eq : score G J X = score G (J \ Q) Z + 36)
    (hn : r ∉ essential G J Q X) (m : Marks G (J.erase r) Y) :
    (keep (J \ Q) Z).card < (keep (J.erase r) Y).card ∧
    score G (J.erase r) Y = score G (J \ Q) Z + 26 := by
  obtain ⟨p,q⟩ := a.retain_tie o b hr eq hn
  refine ⟨?_,(m.toPeak.eq q).trans (a.deleteScore hr o.nodes)⟩
  have lt := card_lt_card (ssubset_of_subset_of_ne (m.le q) (by
    intro e
    have hm : Q.erase r ∈ Y := by rw [e]; exact mem_insert_self ..
    exact a.fresh hr (a.at_full.mp b.nodes) (m.le p hm)))
  rw [← deleted J Q r Z hr]
  have := q.nodes.size
  have := m.nodes.size
  omega

variable [Fintype V]

/-- The omitted member must be essential at a tie. -/
theorem force_tie (a : Whole G J Q) (o : Marks G (J \ Q) Z) (b : Inner G J X)
    (hy : y ∈ Q) (eq : score G J X = score G (J \ Q) Z + 36)
    (m : Best G (J.erase y) Y) (swap : ∀ r ∈ removable G J 5, MaxSplit G (J.erase r)) :
    y ∈ essential G J Q X := by
  by_contra h
  obtain ⟨lt,e⟩ := a.keep_lt o b hy eq h m.marks
  have c := a.essential_count o.toPeak (a.at_full.mp b.nodes)
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (essential G J Q X).card by omega)
  have rq := (mem_essential.mp hr).1
  have sp := swap r (a.all_omit o b.toPeak (by omega) rq)
  have cnt := m.minKeep _ _ sp (a.drop o b rq eq.le (.inr hr))
    ((a.deleteScore rq o.nodes).trans e.symm)
  rw [deleted _ _ _ _ rq] at cnt
  exact lt.not_ge cnt

/-- When B>A, a nonessential omission would lose a unit in the first priority. -/
theorem force_heavy (a : Whole G J Q) (o : Marks G (J \ Q) Z) (b : Inner G J X)
    (p : Marks G J W) (gt : score G (J \ Q) Z + 36 < score G J X)
    (hy : y ∈ Q) (hn : ¬ ColOn G J 5) (hrem : y ∈ removable G J 5)
    (m : Best G (J.erase y) Y) (swap : ∀ r ∈ removable G J 5, MaxSplit G (J.erase r)) :
    y ∈ essential G J Q X := by
  by_contra h
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (essential G J Q X ∩ removable G J 5).card by
    have := a.many o b.toPeak hn hrem gt; omega)
  obtain ⟨re,rr⟩ := mem_inter.mp hr
  have e := a.essential_on_peak b re p.toPeak
  have := m.minScore _ _ (swap _ rr) (a.retain o b p gt re)
  have nx := a.at_full.mp b.nodes
  have := m.marks.best _ (a.extend hy nx)
  have t := a.retainScore hy nx
  have u : degIn G (keep (J \ Q) X) y = 0 := by
    by_contra! ne
    exact h (mem_essential.mpr ⟨hy,Nat.pos_of_ne_zero ne⟩)
  omega
end Whole

end BK9.F.Credit

end

/-! ## Solo -/

section
/- Adapted from the verified Reverse.Six, Trace, Essential, Releases and Unique.
The score credit is doubled to 26 per node. -/
open Finset
namespace BK9.F.Credit
open Reverse K6Free
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D E J L Q P R A B : Finset V} {X Y Z W : Finset (Finset V)} {y z v : V}
variable {x r : V}
variable [Fintype V]
namespace Whole

omit [Fintype V] in
theorem missing_marks (a : Whole G J Q) (b : Inner G J X) (p : Marks G J Y)
    (hr : r ∈ essential G J Q X) :
    degIn G J r = 6 ∧ degIn G (cut Y) r = 0 := by
  obtain ⟨rq,t⟩ := mem_essential.mp hr
  have he := degIn_mono (G := G) (keep_anti (J \ Q) (p.le b.toPeak)) r
  have cap := a.cap rq
  have hsub := (a.at_full.mp p.nodes).sub
  have e := degIn_union (G := G) (disjoint_sdiff (s := cut Y) (t := J \ Q)) r
  rw [union_sdiff_of_subset hsub] at e
  have f := degIn_union (G := G) (disjoint_sdiff (s := Q) (t := J)) r
  rw [union_sdiff_of_subset a.sub] at f
  have := clique_deg a.six rq
  unfold keep at *
  omega

/-- Specialise A-089 to a unique six-clique. The two alternatives
distinguish a changing mark from a family of ordinary moves. -/
theorem moves (a : Whole G J Q) (m : Best G (J.erase y) Y) (g : Minimum G)
    (hy : y ∈ Q) (h : y ∈ removable G (J.erase y)ᶜ 3) :
    (∃ Z, Nodes G (J \ Q) Z ∧ Y = insert (Q.erase y) Z ∧
      ∃ E ⊆ Q, y ∈ E ∧ 3 ≤ E.card ∧ (E = Q ∨ ∀ v ∈ E, degIn G J v = 6) ∧
      ∀ v ∈ E, Best G (J.erase v) (insert (Q.erase v) Z)) ∨
    (Q.erase y ∉ Y ∧ ∃ E ⊆ Q, y ∈ E ∧ 4 ≤ E.card ∧
      ∀ v ∈ E, Best G (J.erase v) Y ∧ degIn G J v = 6 ∧ degIn G (cut Y) v = 0) := by
  obtain ⟨Z,o⟩ := marks_exists G (J \ Q)
  obtain ⟨X,b⟩ := inner_exists G J
  obtain ⟨W,p⟩ := marks_exists G J
  have swap := full_swap m.split (a.sub hy) h
  have hn := m.split.1.not_five g h
  rw [insert_erase (a.sub hy)] at hn
  have hrem := mem_removable.mpr ⟨a.sub hy,m.split.1.1⟩
  by_cases le : score G J X ≤ score G (J \ Q) Z + 36
  · left
    have hall := a.all_omit o b.toPeak (by omega)
    have alt : score G J X < score G (J \ Q) Z + 36 ∨ y ∈ essential G J Q X :=
      le.lt_or_eq.imp_right fun eq => a.force_tie o b hy eq m swap
    have he := m.marks.eq (a.drop o b hy le alt)
    have change : ∀ v ∈ Q, (score G J X < score G (J \ Q) Z + 36 ∨
        v ∈ essential G J Q X) → Best G (J.erase v) (insert (Q.erase v) Z) := by
      intro v hv hv'
      refine m.change (swap _ (hall hv)) (a.drop o b hv le hv') ?_ ?_
      · rw [he,a.deleteScore hv o.nodes,a.deleteScore hy o.nodes]
      · rw [he,deleted _ _ _ _ hv,deleted _ _ _ _ hy]
    refine ⟨Z,o.nodes,he,?_⟩
    rcases le.lt_or_eq with lt|eq
    · exact ⟨Q,Subset.rfl,hy,by rw [a.six.card_eq]; decide,Or.inl rfl,
        fun v hv => change v hv (.inl lt)⟩
    have := a.essential_count o.toPeak (a.at_full.mp b.nodes)
    exact ⟨essential G J Q X,filter_subset ..,alt.resolve_left (by omega),by omega,
      Or.inr (fun _ hv => (a.missing_marks b p hv).1),
      fun _ hv => change _ (mem_essential.mp hv).1 (.inr hv)⟩
  · right
    have gt := not_le.mp le
    have ey := a.force_heavy o b p gt hy hn hrem m swap
    have he := m.marks.eq (a.retain o b p gt ey)
    subst Y
    refine ⟨a.fresh hy (a.at_full.mp p.nodes),essential G J Q X ∩ removable G J 5,
      inter_subset_left.trans (filter_subset ..),mem_inter.mpr ⟨ey,hrem⟩,
      a.many o b.toPeak hn hrem gt,?_⟩
    intro v hv
    obtain ⟨ess,rem⟩ := mem_inter.mp hv
    have vq := (mem_essential.mp ess).1
    have n := a.retain o b p gt ess
    refine ⟨m.change (swap _ rem) n ?_ ?_,a.missing_marks b p ess⟩
    · have := a.essential_on_peak b ess p.toPeak
      have := a.essential_on_peak b ey p.toPeak
      omega
    · have e := n.nodes.size
      have f := m.marks.nodes.size
      rw [card_erase_of_mem (a.sub vq)] at e
      rw [card_erase_of_mem (a.sub hy)] at f
      omega

end Whole

end BK9.F.Credit

end

/-! ## SoloCase -/

section
/- The verified Reverse.Menu interface, using the maximal sparse family
and C001. The option count on each unique-six branch increases by one. -/
open Finset
namespace BK9.F.Credit
open Reverse K6Free
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D E J L Q P R A B : Finset V} {X Y Z W : Finset (Finset V)} {y z v : V}

theorem whole [Fintype V] (a : UniqueSix G J Q) (m : Minimum G) : Whole G J Q := by
  refine ⟨a,BK9.F.Parts.connected m,fun K c h x hx => ?_⟩
  obtain ⟨xk,xj⟩ := mem_inter.mp hx
  by_contra no
  have d := BK9.F.Parts.five m a.six (BK9.F.Parts.mem_part.mpr ⟨K,c,h,xk⟩)
  obtain ⟨P,s,e⟩ := exists_subset_card_eq (show 5 ≤ (anchors G Q x).card from d)
  have sub : P ⊆ Q := s.trans (filter_subset ..)
  have q : G.IsNClique 5 P := ⟨fun _ i _ j => a.six.isClique (sub i) (sub j),e⟩
  have b := q.insert (a := x) fun _ i => (mem_anchors.mp (s i)).2
  exact no ((a.uniq _ (insert_subset xj (sub.trans a.sub)) b) ▸ mem_insert_self ..)

def Menu (G : SimpleGraph V) [DecidableRel G.Adj] (J : Finset V) (y : V) (E : Finset V) :=
  (∃ Z, Side G J ∧ Inner G J Z ∧ Projected G (keep J Z) ∧ E = highs G (keep J Z)) ∨
  ∃ Q ⊆ J, G.IsNClique 6 Q ∧ E ⊆ Q ∧ y ∈ E ∧ 4 ≤ E.card

theorem Menu.large (m : Menu G J y E) : 3 ≤ E.card := by
  rcases m with ⟨L,_,_,k,rfl⟩|⟨_,_,_,_,_,c⟩
  · exact high_count k
  omega

theorem Menu.sub (m : Menu G J y E) : E ⊆ J := by
  rcases m with ⟨L,_,_,k,rfl⟩|⟨_,s,_,u,_,_⟩
  · exact fun v hv => sdiff_subset (mem_highs.mp hv).1
  exact u.trans s

variable [Fintype V]

structure Ordinary (G : SimpleGraph V) [DecidableRel G.Adj] (J : Finset V)
    (y : V) (X : Finset (Finset V)) (E : Finset V) : Prop where
  menu : Menu G J y E
  full : degIn G J y = 6
  miss : degIn G (cut X) y = 0
  options : ∀ z ∈ E, Best G (J.erase z) X ∧ degIn G J z = 6 ∧ degIn G (cut X) z = 0

structure Marked (G : SimpleGraph V) [DecidableRel G.Adj] (J : Finset V)
    (y : V) (X : Finset (Finset V)) (Q E : Finset V) (Z : Finset (Finset V)) : Prop where
  whole : Whole G J Q
  present : y ∈ Q
  others : Nodes G (J \ Q) Z
  marks : X = insert (Q.erase y) Z
  sub : E ⊆ Q
  self : y ∈ E
  many : 3 ≤ E.card
  alt : E = Q ∨ ∀ v ∈ E, degIn G J v = 6
  moves : ∀ v ∈ E, Best G (J.erase v) (insert (Q.erase v) Z)

theorem Best.moves (m : Best G (J.erase y) X) (g : Minimum G)
    (hy : y ∈ J) (h : y ∈ removable G (J.erase y)ᶜ 3) :
    (∃ E, Ordinary G J y X E) ∨ ∃ Q E Z, Marked G J y X Q E Z := by
  have bad := m.split.1.not_five g h
  have d : ∀ v ∈ insert y (J.erase y), degIn G (insert y (J.erase y)) v ≤ 6 :=
    fun _ hv => m.split.delta g h hv
  rw [insert_erase hy] at bad d
  have r := mem_removable.mpr ⟨hy,m.split.1.1⟩
  by_cases six : ∃ Q ⊆ J, G.IsNClique 6 Q
  · obtain ⟨Q,s,c⟩ := six
    have yq := hits_all s c r
    by_cases unique : ∀ R ⊆ J, G.IsNClique 6 R → R = Q
    · have col : ColOn G (J \ Q) 5 := m.split.1.1.mono (Whole.subErase yq)
      have a := whole ⟨s,c,unique,d,col⟩ g
      rcases a.moves m g yq h with ⟨Z,n,eq,E,t,e,l,u,w⟩ | ⟨_,E,t,e,l,w⟩
      · exact .inr ⟨Q,E,Z,a,yq,n,eq,t,e,l,u,w⟩
      exact .inl ⟨E,.inr ⟨Q,s,c,t,e,l⟩,(w y e).2.1,(w y e).2.2,w⟩
    push Not at unique
    obtain ⟨R,u,b,ne⟩ := unique
    obtain ⟨l,e,w⟩ := multi_swap g b c u s ne bad hy h d m
    exact .inl ⟨R ∩ Q,.inr ⟨Q,s,c,inter_subset_right,e,by omega⟩,(w y e).2.1,(w y e).2.2,w⟩
  push Not at six
  have a : Side G J := ⟨bad,d,six⟩
  obtain ⟨Z,k⟩ := inner_exists G J
  obtain ⟨l,_,f,_,u,mv⟩ := ordinary a g k m hy h
  exact .inl ⟨_,.inl ⟨Z,a,k,l,rfl⟩,f,u,mv⟩
end BK9.F.Credit

end

/-! ## Pivot -/

section
open Finset
namespace BK9.F.Credit
open Reverse K6Free
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D E J L Q P R A B : Finset V} {X Y Z W : Finset (Finset V)} {y z v : V}

open BK9.F.Parts
variable [Fintype V]

/-- A marked part, identified by all its vertices in the original graph. -/
def Group (G : SimpleGraph V) (X : Finset (Finset V)) (P : Finset V) : Prop :=
  Piece G P ∧ ∃ Q ∈ X, Q ⊆ P

def Belongs (G : SimpleGraph V) (X : Finset (Finset V)) (x : V) : Prop :=
  ∃ P, Group G X P ∧ x ∈ P

theorem identify (m : Minimum G) (n : Node G D Q) (p : Piece G P) (s : Q ⊆ P) : P ∩ D = Q := by
  obtain ⟨q,R,b,e⟩ := node_iff m |>.mp n
  obtain ⟨i,k⟩ := card_pos.mp (show 0 < Q.card by rw [q.card_eq];decide)
  have eq := p.same b m (fun d => disjoint_left.mp d (s k) (mem_inter.mp (e.symm ▸ k)).1)
  exact eq ▸ e

theorem Group.trace (a : Group G X P) (m : Minimum G) (n : Nodes G D X) : P ∩ D ∈ X := by
  obtain ⟨q,j,s⟩ := a.2
  rwa [identify m (n _ j) a.1 s]

theorem Group.cover (a : Group G X P) (m : Minimum G) (n : Nodes G D X)
    (v : y ∈ P) (u : y ∈ D) : y ∈ cut X :=
  Quota.cut_mem (a.trace m n) (mem_inter.mpr ⟨v,u⟩)

theorem Group.near (a : Group G X P) (m : Minimum G) (n : Nodes G D X)
    (v : y ∈ P) (u : y ∉ D) : 4 ≤ degIn G (P ∩ D) y := by
  have q := (n _ (a.trace m n)).2.1
  have b : (P ∩ D) \ anchors G (P ∩ D) y ⊆ (P ∩ D) \ keys G P := by
    intro i j
    obtain ⟨p,f⟩ := mem_sdiff.mp j
    exact mem_sdiff.mpr ⟨p,fun k => f (mem_anchors.mpr ⟨p,
      (mem_keys.mp k).2 _ v (fun e => u (e ▸ (mem_inter.mp p).2))⟩)⟩
  have := (card_le_card b).trans (a.1.one m inter_subset_left (fun _ x _ y => q.isClique x y))
  have := card_sdiff_add_card_eq_card (show anchors G (P ∩ D) y ⊆ P ∩ D from filter_subset ..)
  have := q.card_eq
  unfold degIn
  omega

theorem Belongs.near (a : Belongs G X y) (m : Minimum G) (n : Nodes G D X)
    (u : y ∉ D) : 4 ≤ degIn G (cut X) y := by
  obtain ⟨_,p,v⟩ := a
  exact (p.near m n v u).trans (degIn_mono (Quota.cut_mem (p.trace m n)) _)

theorem group_add (m : Minimum G) (c : G.IsNClique 6 Q) (h : y ∈ Q) :
    Group G (insert (Q.erase y) Z) P ↔ P = part G Q ∨ Group G Z P := by
  constructor
  · rintro ⟨p,R,j,s⟩
    rcases mem_insert.mp j with rfl|k
    · obtain ⟨i,t⟩ := card_pos.mp (show 0 < (Q.erase y).card by rw [(unique_minus c h).card_eq];decide)
      exact .inl (p.six_eq m c (fun d => disjoint_left.mp d (mem_erase.mp t).2 (s t))).symm
    exact .inr ⟨p,R,k,s⟩
  rintro (rfl|⟨p,R,k,s⟩)
  · exact ⟨⟨_,c,rfl⟩,_,mem_insert_self ..,(erase_subset ..).trans (Parts.self c)⟩
  exact ⟨p,R,mem_insert_of_mem k,s⟩
end BK9.F.Credit

end
