import Seven.Children

/-! Global minimum order without an edge-count tie break. -/
open Finset
namespace BK9.Reverse

structure Minimum {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop extends Counterexample G where
  fewest : ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj], Counterexample H → Fintype.card V ≤ Fintype.card W

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- If BK9 fails, minimise order across the whole class of counterexamples. -/
theorem exists_minimum (h : ¬ Statement) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V)
      (_ : DecidableRel G.Adj), Minimum G := by
  classical
  let P : ℕ → Prop := fun n => ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
    (G : SimpleGraph V) (_ : DecidableRel G.Adj), Counterexample G ∧ Fintype.card V = n
  have hP : ∃ n, P n := by
    unfold Statement at h
    push Not at h
    obtain ⟨V, i1, i2, G, i3, h1, h2, h3⟩ := h
    exact ⟨_, V, i1, i2, G, i3, ⟨h1, h2, h3⟩, rfl⟩
  obtain ⟨V, i1, i2, G₀, i3, hG₀, hcard⟩ := Nat.find_spec hP
  refine ⟨V, i1, i2, G₀, i3, hG₀, ?_⟩
  intro W _ _ H _ hH
  rw [hcard]
  exact Nat.find_min' hP ⟨W, inferInstance, inferInstance, H, inferInstance, hH, rfl⟩

theorem Minimum.childMinimal (hG : Minimum G) : ChildMinimal G := by
  classical
  refine ⟨hG.toCounterexample, fun G' _ f R hn _ hd hK => ?_⟩
  let S := R.image f
  change ColOn G' S 8
  rw [colOn_iff]
  by_contra hno
  have hC : Counterexample (G'.induce (↑S : Set V)) := by
    refine ⟨fun v => ?_, ?_, hno⟩
    · rw [degree_induce_eq_degIn]; exact hd v.1 v.2
    · intro K hcl
      refine hK (K.map (Function.Embedding.subtype _)) ?_ ?_
      · intro x hx
        obtain ⟨y, -, rfl⟩ := mem_map.mp hx
        exact y.2
      · refine ⟨?_, by rw [card_map]; exact hcl.card_eq⟩
        intro a ha b hb hab
        obtain ⟨a', ha', rfl⟩ := mem_map.mp (mem_coe.mp ha)
        obtain ⟨b', hb', rfl⟩ := mem_map.mp (mem_coe.mp hb)
        exact hcl.isClique ha' hb' (fun h => hab (congrArg _ h))
  have h1 := hG.fewest _ (G'.induce (↑S : Set V)) hC
  have h2 : Fintype.card (↑S : Set V) = S.card := by simp
  have h3 : S.card < Fintype.card V := by
    rw [← card_univ]; exact card_lt_card (Finset.ssubset_univ_iff.mpr hn)
  omega

theorem Minimum.crit (hG : Minimum G) : Crit G 8 univ := by
  refine ⟨fun h => hG.not_colorable ((colOn_univ_iff G 8).mp h),
    fun v _ => hG.childMinimal.colOn ?_⟩
  intro h
  exact notMem_erase v univ (by rw [h]; exact mem_univ v)

omit [DecidableEq V] in
theorem Minimum.hasSix (hG : Minimum G) : ∃ Q, G.IsNClique 6 Q := by
  classical
  by_contra! h
  exact hG.not_colorable (K6Free.colorable_of_cliqueFree_six hG.degree_le (fun Q => h Q))

/-- The minimum-order reduction. -/
def Reduction : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (F : SimpleGraph W)
    [DecidableRel F.Adj], Minimum F → ∃ Q, F.IsNClique 7 Q

/-- The two remaining cases, under the precise global minimum hypothesis. -/
def Excludes (k : ℕ) : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (F : SimpleGraph W)
    [DecidableRel F.Adj], Minimum F → F.CliqueFree (k+1) → F.CliqueFree k

theorem finish (r : Reduction) (seven : Excludes 7) (eight : Excludes 8) : Statement := by
  by_contra hn
  obtain ⟨W, f, e, F, a, hF⟩ := exists_minimum hn
  obtain ⟨Q, hQ⟩ := r W F hF
  exact seven W F hF (eight W F hF hF.cliqueFree) Q hQ

end BK9.Reverse

/-! Optimal splits. D determines H up to equality by complementation.
The hole belongs to H. A vertex of H is removable when its omission suffices. -/
open Finset
namespace BK9.Reverse
open K6Free

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D H : Finset V} {x y z : V}

def Split (G : SimpleGraph V) (D : Finset V) : Prop :=
  ColOn G D 5 ∧ (removable G Dᶜ 3).Nonempty

def MaxSplit (G : SimpleGraph V) (D : Finset V) : Prop :=
  Split G D ∧ ∀ E, Split G E → D.card ≤ E.card

omit [DecidableRel G.Adj] in
theorem split_iff : Split G D ↔ ∃ x R, Feasible G univ x D R := by
  constructor
  · rintro ⟨hd,y,hy⟩
    obtain ⟨h1,h2⟩ := mem_removable.mp hy
    refine ⟨y, Dᶜ.erase y, mem_univ _, ?_, ?_, hd, h2⟩
    · ext v
      simp only [mem_union, mem_erase, mem_compl, mem_univ, and_true] at *
      grind
    · exact disjoint_left.mpr fun v hv hv' => (mem_compl.mp (mem_erase.mp hv').2) hv
  · rintro ⟨x,R,hf⟩
    have hcmp : Dᶜ = insert x R := by
      ext v
      have hv := mem_univ v
      have hx := hf.notMem_left
      have hs : v ∈ D → v ∈ R → False := fun h => disjoint_left.mp hf.2.2.1 h
      rw [← hf.union_insert_right, mem_union, mem_insert] at hv
      rw [mem_compl, mem_insert]
      grind
    refine ⟨hf.2.2.2.1, x, mem_removable.mpr ?_⟩
    rw [hcmp,erase_insert hf.notMem_right]
    exact ⟨mem_insert_self .., hf.2.2.2.2⟩

omit [DecidableRel G.Adj] in
theorem Split.feasible (s : Split G D) (hy : y ∈ removable G Dᶜ 3) :
    Feasible G univ y D (Dᶜ.erase y) := by
  obtain ⟨h1,h2⟩ := mem_removable.mp hy
  refine ⟨mem_univ _, ?_, ?_, s.1, h2⟩
  · ext v
    simp only [mem_union, mem_erase, mem_compl, mem_univ, and_true] at *
    grind
  · exact disjoint_left.mpr fun v hv hv' => (mem_compl.mp (mem_erase.mp hv').2) hv

theorem Minimum.maxSplit (g : Minimum G) : ∃ D, MaxSplit G D := by
  classical
  obtain ⟨x,D,R,h⟩ := exists_optimal g.crit
  let T := univ.filter (Split G)
  have hd : D ∈ T := mem_filter.mpr ⟨mem_univ _, split_iff.mpr ⟨x,R,h.1⟩⟩
  obtain ⟨E,he,hm⟩ := exists_min_image T card ⟨D,hd⟩
  exact ⟨E, (mem_filter.mp he).2, fun F hf => hm _ (mem_filter.mpr ⟨mem_univ _,hf⟩)⟩

theorem Split.not_three (s : Split G D) (g : Minimum G) : ¬ ColOn G Dᶜ 3 := by
  intro hc
  exact g.crit.1 (by simpa using colOn_union_add s.1 hc)

theorem Split.not_five (s : Split G D) (g : Minimum G) (hy : y ∈ removable G Dᶜ 3) :
    ¬ ColOn G (insert y D) 5 := (s.feasible hy).not_colOn_left g.crit

theorem Split.degree (s : Split G D) (g : Minimum G) (hy : y ∈ removable G Dᶜ 3) :
    3 ≤ degIn G Dᶜ y ∧ degIn G Dᶜ y ≤ 4 := by
  have h := s.feasible hy
  have a := h.three_le g.crit
  have b := h.five_le g.crit
  have c := h.degIn_add_le.trans (g.degree_le y)
  rw [degIn_erase_self] at a c
  omega

omit [DecidableRel G.Adj] in
theorem MaxSplit.exchange (s : MaxSplit G D) (hy : y ∈ removable G Dᶜ 3)
    (hz : z ∈ removable G (insert y D) 5) : MaxSplit G ((insert y D).erase z) := by
  obtain ⟨h1,h2⟩ := mem_removable.mp hz
  have h := s.1.feasible hy
  refine ⟨split_iff.mpr ⟨z, _, h.move_left h1 h2⟩, fun E he => ?_⟩
  rw [card_erase_of_mem h1,card_insert_of_notMem h.notMem_left]
  exact s.2 E he

omit [DecidableRel G.Adj] in
theorem MaxSplit.cannot_add (s : MaxSplit G D) (hy : y ∈ removable G Dᶜ 3)
    (hx : x ∈ D) : ¬ ColOn G (insert x (Dᶜ.erase y)) 3 := by
  intro hc
  have hxy := (s.1.feasible hy).notMem_left
  have hm := s.2 (D.erase x) ⟨s.1.1.mono (erase_subset ..), y, mem_removable.mpr
    ⟨mem_compl.mpr (fun h => hxy (mem_erase.mp h).2), hc.mono (by
      intro w hw
      simp only [mem_erase, mem_compl, mem_insert] at *
      grind)⟩⟩
  exact (card_lt_card (erase_ssubset hx)).not_ge hm

theorem MaxSplit.delta (s : MaxSplit G D) (g : Minimum G) (hy : y ∈ removable G Dᶜ 3)
    (hx : x ∈ insert y D) : degIn G (insert y D) x ≤ 6 := by
  have h := s.1.feasible hy
  have hab : x ∉ Dᶜ.erase y := by
    simp only [mem_insert, mem_erase, mem_compl] at *
    grind
  have hc : ¬ ColOn G (insert x (Dᶜ.erase y)) 3 := by
    rcases mem_insert.mp hx with rfl | hm
    · exact h.not_colOn_right g.crit
    · exact s.cannot_add hy hm
  have hl : 3 ≤ degIn G (Dᶜ.erase y) x := by
    by_contra! hlt
    apply hc
    apply colOn_of_degIn_lt (v := x)
    · rw [erase_insert hab]; exact h.2.2.2.2
    · rwa [degIn_insert_self]
  have hd : Disjoint (insert y D) (Dᶜ.erase y) := by
    rw [disjoint_left]; simp; grind
  have hu := (degIn_le_degree (G := G) (insert y D ∪ Dᶜ.erase y) x).trans (g.degree_le x)
  rw [degIn_union hd] at hu
  omega

theorem MaxSplit.delta_D (s : MaxSplit G D) (g : Minimum G) (hx : x ∈ D) : degIn G D x ≤ 6 := by
  obtain ⟨y,hy⟩ := s.1.2
  exact (degIn_mono (subset_insert y D) x).trans (s.delta g hy (mem_insert_of_mem hx))

end BK9.Reverse

/-! The density optimisation, with twice the undirected edge counts.
No clique-intersection theorem is needed for the lattice or the strict estimate. -/
open Finset
namespace BK9.Reverse
open K6Free

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D E Q R : Finset V} {X Y : Finset (Finset V)}

/-- Five members of a six-clique forming the entire trace of its part on D.
Under the overlap hypothesis, intersecting six-cliques are in one part. -/
def Node (G : SimpleGraph V) (D Q : Finset V) : Prop :=
  Q ⊆ D ∧ G.IsNClique 5 Q ∧ ∃ K, G.IsNClique 6 K ∧ Q ⊆ K ∧
    ∀ L, G.IsNClique 6 L → ¬ Disjoint L K → L ∩ D ⊆ Q

def Nodes (G : SimpleGraph V) (D : Finset V) (X : Finset (Finset V)) : Prop :=
  ∀ Q ∈ X, Node G D Q

def cut (X : Finset (Finset V)) := X.biUnion id
def keep (D : Finset V) (X : Finset (Finset V)) := D \ cut X

omit [DecidableRel G.Adj] in
theorem Node.unique (a : Node G D Q) (b : Node G D R) (h : ¬ Disjoint Q R) : Q = R := by
  obtain ⟨hq,eq,K,ck,hk,_⟩ := a
  obtain ⟨_,er,L,_,hl,hm⟩ := b
  apply eq_of_subset_of_card_le _ (by rw [eq.card_eq,er.card_eq])
  exact (subset_inter hk hq).trans (hm K ck fun d => h (d.mono hk hl))

omit [DecidableRel G.Adj] in
theorem Nodes.disj (a : Nodes G D X) : (X : Set (Finset V)).PairwiseDisjoint id := by
  intro Q hQ R hR ne
  exact of_not_not fun h => ne ((a Q hQ).unique (a R hR) h)

omit [DecidableRel G.Adj] in
theorem Nodes.mono (a : Nodes G D X) (b : Y ⊆ X) : Nodes G D Y := fun Q h => a Q (b h)

omit [DecidableRel G.Adj] in
theorem Nodes.sub (a : Nodes G D X) : cut X ⊆ D :=
  biUnion_subset.mpr fun Q h => (a Q h).1

omit [DecidableRel G.Adj] in
theorem Nodes.count (a : Nodes G D X) : (cut X).card = 5 * X.card := by
  unfold cut
  rw [card_biUnion a.disj]
  calc
    _ = ∑ _Q ∈ X, 5 := sum_congr rfl fun Q h => (a Q h).2.1.card_eq
    _ = _ := by simp [Nat.mul_comm]

omit [DecidableRel G.Adj] in
theorem Nodes.size (a : Nodes G D X) : (keep D X).card + 5 * X.card = D.card := by
  rw [← a.count]
  exact card_sdiff_add_card_eq_card a.sub

def score (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) (X : Finset (Finset V)) :=
  e2 G (keep D X) + 24 * X.card

structure Peak (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V)
    (X : Finset (Finset V)) : Prop where
  nodes : Nodes G D X
  best : ∀ Y, Nodes G D Y → score G D Y ≤ score G D X

structure Marks (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V)
    (X : Finset (Finset V)) : Prop extends Peak G D X where
  few : ∀ Y, Peak G D Y → X.card ≤ Y.card

/-- Ordered pairs make supermodularity a statement about inclusions. -/
def arcs (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) :=
  (D ×ˢ D).filter fun e => G.Adj e.1 e.2

omit [DecidableEq V] in
@[simp] theorem mem_arcs {e : V × V} : e ∈ arcs G D ↔ e.1 ∈ D ∧ e.2 ∈ D ∧ G.Adj e.1 e.2 := by
  simp [arcs,and_assoc]

omit [DecidableEq V] in
theorem arcs_card : (arcs G D).card = e2 G D := by
  unfold arcs e2 degIn anchors
  rw [card_filter, sum_product]
  simp only [card_filter]

theorem e2_super (G : SimpleGraph V) [DecidableRel G.Adj] (D E : Finset V) :
    e2 G D + e2 G E ≤ e2 G (D ∪ E) + e2 G (D ∩ E) := by
  simp only [← arcs_card]
  rw [← card_union_add_card_inter]
  apply Nat.add_le_add <;> apply card_le_card <;> intro e <;>
    simp only [mem_union,mem_inter,mem_arcs] <;> tauto

omit [DecidableEq V] in
theorem e2_mono (G : SimpleGraph V) [DecidableRel G.Adj] (s : D ⊆ E) : e2 G D ≤ e2 G E := by
  simp only [← arcs_card]
  apply card_le_card
  intro e he
  obtain ⟨a,b,c⟩ := mem_arcs.mp he
  exact mem_arcs.mpr ⟨s a,s b,c⟩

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

theorem Minimum.best (g : Minimum G) : ∃ D X, Best G D X := by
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

end BK9.Reverse

/-! Edge budgets for marked nodes. All counts are actual cardinalities,
with each internal edge of a vertex set counted in both directions by e2. -/
open Finset
namespace BK9.Reverse
open K6Free
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D E M N Q : Finset V} {X Y : Finset (Finset V)} {x y : V}

def links (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :=
  ∑ v ∈ S, degIn G T v

omit [DecidableEq V] in
theorem links_symm (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    links G S T = links G T S := by
  simp only [links,degIn,anchors,card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  by_cases a : G.Adj u v
  · simp [a,a.symm]
  · have b : ¬ G.Adj v u := fun h => a h.symm
    simp [a,b]

omit [DecidableEq V] in
theorem links_mono (G : SimpleGraph V) [DecidableRel G.Adj] (a : D ⊆ E) (b : M ⊆ N) :
    links G D M ≤ links G E N :=
  (sum_le_sum (fun v _ => degIn_mono (G := G) b v)).trans (sum_le_sum_of_subset a)

theorem links_union (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (h : Disjoint D E) : links G S (D ∪ E) = links G S D + links G S E := by
  simp only [links,degIn_union h,sum_add_distrib]

theorem edges_join (G : SimpleGraph V) [DecidableRel G.Adj] (h : Disjoint D E) :
    e2 G (D ∪ E) = e2 G D + e2 G E + 2 * links G D E := by
  change links G (D ∪ E) (D ∪ E) = links G D D + links G E E + _
  rw [links_union G _ h,links_symm G _ D,links_symm G _ E,
      links_union G _ h,links_union G _ h,links_symm G E D]
  omega

theorem clique_deg {n : ℕ} (h : G.IsNClique n Q) (hx : x ∈ Q) :
    degIn G Q x + 1 = n :=
  (CliqueOn.degIn_add_one (G := G) (D := Q)
    (fun _ a _ b ne => h.isClique a b ne) hx).trans h.card_eq

theorem five_edges (h : G.IsNClique 5 Q) : e2 G Q = 20 := by
  calc
    _ = ∑ _x ∈ Q, 4 := sum_congr rfl fun x hx => by have := clique_deg h hx; omega
    _ = _ := by simp [h.card_eq]

omit [DecidableRel G.Adj] in
@[simp] theorem mem_cut : x ∈ cut X ↔ ∃ Q ∈ X, x ∈ Q := by simp [cut]

omit [DecidableRel G.Adj] in
theorem Nodes.uniqueAt (n : Nodes G D X) (hx : x ∈ Q) (hq : Q ∈ X)
    (hr : E ∈ X) (he : x ∈ E) : Q = E :=
  (n Q hq).unique (n E hr) fun h => disjoint_left.mp h hx he

omit [DecidableRel G.Adj] in
theorem Nodes.restore (n : Nodes G D X) (s : Y ⊆ X) :
    keep D (X \ Y) = keep D X ∪ cut Y := by
  ext x
  simp only [keep,mem_sdiff,mem_union,mem_cut]
  constructor
  · rintro ⟨hD,h⟩
    by_cases hc : ∃ Q ∈ X, x ∈ Q
    · obtain ⟨Q,hq,hx⟩ := hc
      exact Or.inr ⟨Q,of_not_not fun hn => h ⟨Q,⟨hq,hn⟩,hx⟩,hx⟩
    · exact Or.inl ⟨hD,hc⟩
  · rintro (⟨a,b⟩ | ⟨Q,hq,hx⟩)
    · exact ⟨a,fun ⟨R,hr,h⟩ => b ⟨R,hr.1,h⟩⟩
    · refine ⟨(n _ (s hq)).1 hx,fun ⟨R,hr,h⟩ => hr.2 ?_⟩
      rwa [← n.uniqueAt hx (s hq) hr.1 h]

omit [DecidableRel G.Adj] in
theorem keep_disjoint (D : Finset V) (s : Y ⊆ X) : Disjoint (keep D X) (cut Y) := by
  apply disjoint_left.mpr
  intro v hv hw
  obtain ⟨Q,hq,h⟩ := mem_cut.mp hw
  exact (mem_sdiff.mp hv).2 (mem_cut.mpr ⟨Q,s hq,h⟩)

/-- Strict reinsertion inequality. The term e2 includes twenty per node. -/
theorem Marks.sparse (a : Marks G D X) (s : Y ⊆ X) (hy : Y.Nonempty) :
    e2 G (cut Y) + 2 * links G (cut Y) (keep D X) < 24 * Y.card := by
  have h := a.strict (sdiff_ssubset s hy)
  unfold score at h
  rw [a.nodes.restore s,edges_join G (keep_disjoint _ s),links_symm] at h
  have := card_sdiff_add_card_eq_card s
  omega

theorem Marks.one (a : Marks G D X) (hq : Q ∈ X) :
    links G Q (keep D X) ≤ 1 := by
  have h := a.sparse (singleton_subset_iff.mpr hq) (singleton_nonempty _)
  have e : cut {Q} = Q := by ext; simp
  rw [e,five_edges (a.nodes _ hq).2.1,card_singleton] at h
  omega

/-- External degree budget, counted with both ends of each link between
nodes. This form is convenient for removing a node and restoring it last. -/
theorem Marks.budget (a : Marks G D X) (s : Y ⊆ X) (hy : Y.Nonempty) :
    (∑ Q ∈ Y, links G Q ((cut Y ∪ keep D X) \ Q)) + links G (cut Y) (keep D X)
      < 4 * Y.card := by
  let U := cut Y ∪ keep D X
  have ny := a.nodes.mono s
  have each : ∀ Q ∈ Y, links G Q U = 20 + links G Q (U \ Q) := by
    intro Q hQ
    have sub : Q ⊆ U := fun v hv => mem_union_left _ (mem_cut.mpr ⟨Q,hQ,hv⟩)
    have dj : Disjoint Q (U \ Q) :=
      disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
    have e := links_union G Q dj
    rw [union_sdiff_of_subset sub] at e
    exact e.trans (congrArg (· + _) (five_edges (ny _ hQ).2.1))
  have total : links G (cut Y) U = ∑ Q ∈ Y, links G Q U :=
    sum_biUnion ny.disj
  rw [sum_congr rfl each, sum_add_distrib, sum_const, smul_eq_mul] at total
  unfold U at *
  rw [links_union G _ (keep_disjoint _ s).symm] at total
  have h := a.sparse s hy
  change links G (cut Y) (cut Y) + _ < _ at h
  omega

theorem Marks.peel (a : Marks G D X) (s : Y ⊆ X) (hy : Y.Nonempty) :
    ∃ Q ∈ Y, links G Q ((cut Y ∪ keep D X) \ Q) ≤ 3 := by
  by_contra! hn
  have h := sum_le_sum (s := Y) (fun Q hQ => Nat.succ_le_of_lt (hn Q hQ))
  rw [sum_const,smul_eq_mul] at h
  have := a.budget s hy
  omega
end BK9.Reverse

/-! All deleted nodes can be coloured, even after adding
one inequality with one endpoint on a deleted node. -/
open Finset
namespace BK9.Reverse
open K6Free

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S T D Q : Finset V} {X Y : Finset (Finset V)} {x y : V}

def cross (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :=
  (S ×ˢ T).filter fun p => G.Adj p.1 p.2

omit [DecidableEq V] in
@[simp] theorem cross_mem {e : V × V} :
    e ∈ cross G S T ↔ e.1 ∈ S ∧ e.2 ∈ T ∧ G.Adj e.1 e.2 := by
  simp [cross,and_assoc]

omit [DecidableEq V] in
theorem cross_size : (cross G S T).card = links G S T := by
  simp only [cross, links, card_filter, sum_product, degIn, anchors]

/-- The relative shift argument of BK9.CutIdentity, with no criticality assumption. -/
theorem color_join {k : ℕ} (hS : ColOn G S k) (hT : ColOn G T k)
    (h : links G S T < k) : ColOn G (S ∪ T) k := by
  obtain ⟨c,hc,hc'⟩ := hS
  obtain ⟨d,hd,hd'⟩ := hT
  let bad : V × V → ℕ := fun e => (c e.1 + (k - d e.2)) % k
  obtain ⟨t,ht,hb⟩ := exists_mem_notMem_of_card_lt_card
    (s := (cross G S T).image bad) (t := range k)
    (by rw [card_range]; exact card_image_le.trans_lt (by rwa [cross_size]))
  have ht' := mem_range.mp ht
  have safe : ∀ u ∈ S, ∀ v ∈ T, G.Adj u v → c u ≠ (d v + t) % k := by
    intro u hu v hv ha he
    refine hb (mem_image.mpr ⟨(u,v),cross_mem.mpr ⟨hu,hv,ha⟩,?_⟩)
    have hdv := hd v hv
    change (c u + (k - d v)) % k = t
    rw [he, Nat.mod_add_mod, show d v + t + (k - d v) = t + k by omega,
        Nat.add_mod_right,Nat.mod_eq_of_lt ht']
  refine ⟨fun v => if v ∈ S then c v else (d v + t) % k, ?_, ?_⟩
  · intro v hv
    dsimp only
    split
    · exact hc _ (by assumption)
    · exact Nat.mod_lt _ (by omega)
  · intro u hu v hv ha
    by_cases a : u ∈ S <;> by_cases b : v ∈ S <;> simp only [a,b,ite_true,ite_false]
    · exact hc' u a v b ha
    · exact safe _ a _ ((mem_union.mp hv).resolve_left b) ha
    · exact (safe _ b _ ((mem_union.mp hu).resolve_left a) ha.symm).symm
    · intro he
      have au := (mem_union.mp hu).resolve_left a
      have bv := (mem_union.mp hv).resolve_left b
      exact hd' u au v bv ha (Nat.ModEq.eq_of_lt_of_lt
        (Nat.ModEq.add_right_cancel' t (show d u + t ≡ d v + t [MOD k] from he))
        (hd u au) (hd v bv))

theorem link_extra (h : Disjoint S T) (x y : V) :
    links (G ⊔ SimpleGraph.edge x y) S T ≤ links G S T + 1 := by
  rw [← cross_size, ← cross_size]
  let w := if x ∈ S then (x,y) else (y,x)
  refine (card_le_card (t := insert w (cross G S T)) ?_).trans (card_insert_le ..)
  rintro ⟨u,v⟩ he
  obtain ⟨a,b,c⟩ := cross_mem.mp he
  rw [SimpleGraph.sup_adj,SimpleGraph.edge_adj] at c
  rcases c with e | ⟨(⟨rfl,rfl⟩|⟨rfl,rfl⟩),_⟩
  · exact mem_insert_of_mem (cross_mem.mpr ⟨a,b,e⟩)
  · exact mem_insert.mpr (Or.inl (by simp [w,a]))
  · have hn : v ∉ S := fun hv => disjoint_left.mp h hv b
    exact mem_insert.mpr (Or.inl (by simp [w,hn]))

theorem Marks.fill (m : Marks G D X) (x y : V)
    (hc : ColOn (G ⊔ SimpleGraph.edge x y) (keep D X) 5) (s : Y ⊆ X) :
    ColOn (G ⊔ SimpleGraph.edge x y) (cut Y ∪ keep D X) 5 := by
  induction Y using Finset.strongInductionOn with
  | _ Y ih =>
    rcases Y.eq_empty_or_nonempty with rfl|hne
    · simpa [cut] using hc
    obtain ⟨Q,hq,hb⟩ := m.peel s hne
    have eq : cut Y ∪ keep D X = Q ∪ (cut (Y.erase Q) ∪ keep D X) := by
      have e : cut Y = Q ∪ cut (Y.erase Q) := by
        conv => lhs; rw [← insert_erase hq]
        simp only [cut,biUnion_insert,id]
      rw [e,union_assoc]
    have dis : Disjoint Q (cut (Y.erase Q) ∪ keep D X) := by
      apply disjoint_left.mpr
      intro w hw hr
      rcases mem_union.mp hr with a|b
      · obtain ⟨R,hR,h⟩ := mem_cut.mp a
        exact (mem_erase.mp hR).1 (m.nodes.uniqueAt h (s (mem_erase.mp hR).2) (s hq) hw)
      · exact (mem_sdiff.mp b).2 (mem_cut.mpr ⟨Q,s hq,hw⟩)
    rw [eq]
    apply color_join (colOn_of_card_le (m.nodes _ (s hq)).2.1.card_eq.le)
      (ih _ (erase_ssubset hq) ((erase_subset ..).trans s))
    have es : (cut Y ∪ keep D X) \ Q = cut (Y.erase Q) ∪ keep D X := by
      rw [eq]; ext v
      have hh := fun (hv : v ∈ Q) => disjoint_left.mp dis hv
      rw [mem_sdiff,mem_union]
      tauto
    rw [es] at hb
    exact (link_extra dis x y).trans_lt (by omega)

theorem Marks.inequality (m : Marks G D X) (hc : ColOn G (keep D X) 5)
    (hx : x ∈ cut X) (hy : y ∈ D) (hne : x ≠ y) :
    ∃ c : V → ℕ, (∀ a ∈ D, c a < 5) ∧
      (∀ a ∈ D, ∀ b ∈ D, G.Adj a b → c a ≠ c b) ∧ c x ≠ c y := by
  obtain ⟨c,hc,hc'⟩ := hc
  have hf : ColOn (G ⊔ SimpleGraph.edge x y) (keep D X) 5 := by
    refine ⟨c,hc,fun a ha b hb he => ?_⟩
    rw [SimpleGraph.sup_adj,SimpleGraph.edge_adj] at he
    rcases he with h|⟨(⟨rfl,rfl⟩|⟨rfl,rfl⟩),_⟩
    · exact hc' _ ha _ hb h
    · exact ((mem_sdiff.mp ha).2 hx).elim
    · exact ((mem_sdiff.mp hb).2 hx).elim
  have h := m.fill x y hf Subset.rfl
  unfold keep at h
  rw [union_sdiff_of_subset m.nodes.sub] at h
  obtain ⟨f,a,b⟩ := h
  refine ⟨f,a,fun u hu v hv he => b u hu v hv (Or.inl he),b x (m.nodes.sub hx) y hy ?_⟩
  exact Or.inr ((SimpleGraph.edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩,hne⟩)
end BK9.Reverse
