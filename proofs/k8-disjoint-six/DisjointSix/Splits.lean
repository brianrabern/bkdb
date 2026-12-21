import DisjointSix.Minimality

/-! ## Reverse.Minimum -/

section
/-! Global minimum in B reverse 006. In particular no edge-maximality assumption. -/
open Finset
namespace BK9.Reverse

structure Minimum {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop extends Counterexample G where
  fewest : ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj], Counterexample H → Fintype.card V ≤ Fintype.card W

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem minimum_of_mule (h : Mule G) : Minimum G :=
  ⟨h.toCounterexample, h.fewest⟩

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
  exact hG.not_colorable (K6Free.k6free_colorable_final hG.degree_le (fun Q => h Q))

/-- The precise statement sought in B reverse 006. -/
def Reduction : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (F : SimpleGraph W)
    [DecidableRel F.Adj], Minimum F → ∃ Q, F.IsNClique 7 Q

/-- The two remaining cases, under the precise global minimum hypothesis. -/
def Excludes (k : ℕ) : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (F : SimpleGraph W)
    [DecidableRel F.Adj], Minimum F → F.CliqueFree (k+1) → F.CliqueFree k

theorem finish (r : Reduction) (seven : Excludes 7) (eight : Excludes 8) : Statement := by
  by_contra hn
  obtain ⟨W, f, e, F, a, h⟩ := exists_mule hn
  have hF := minimum_of_mule h
  obtain ⟨Q, hQ⟩ := r W F hF
  exact seven W F hF (eight W F hF h.cliqueFree) Q hQ

end BK9.Reverse

end

/-! ## Reverse.Split -/

section
/-! Splits in A-089 §1. D determines H up to equality by complementation.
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

end

/-! ## Reverse.Density -/

section
/-! The optimisation in A-089 §2, with twice the undirected edge counts.
No clique-intersection theorem is needed for the lattice or the strict estimate. -/
open Finset
namespace BK9.Reverse
open K6Free

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D E Q R : Finset V} {X Y : Finset (Finset V)}

/-- Five members of a six-clique forming the entire trace of its part on D.
On graphs satisfying A-045, intersecting six-cliques are in one part. -/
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

end

/-! ## Reverse.Sparsity -/

section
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

end

/-! ## Reverse.Restore -/

section
/-! A-089 §4. All deleted nodes can be coloured, even after adding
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

end

/-! ## Reverse.Six -/

section
/-! A-089 §4 and reverse 006 §1. A non-removable member of the unique
six-clique forces all five other links into the largest retained set. -/
open Finset
namespace BK9.Reverse
open K6Free

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q O P J : Finset V} {X : Finset (Finset V)} {x y z r : V}

/-- A list extension in which each row of P has at most one prohibition. -/
theorem row_extension {c : V → ℕ} (hc : ∀ a ∈ O, c a < 5)
    (ha : ∀ a ∈ O, ∀ b ∈ O, G.Adj a b → c a ≠ c b)
    (size : P.card = 5) (cap : ∀ p ∈ P, degIn G O p ≤ 1)
    (spare : ∀ d ∈ range 5, ∃ p ∈ P, ∀ x ∈ anchors G O p, c x ≠ d) :
    ColOn G (P ∪ O) 5 := by
  let L := fun p => range 5 \ (anchors G O p).image c
  have hall : ∀ T ⊆ P, T.card ≤ (T.biUnion L).card := by
    intro T ht
    rcases T.eq_empty_or_nonempty with rfl|hne
    · simp
    by_cases eq : T = P
    · subst T
      rw [size,← card_range 5]
      apply card_le_card
      intro d hd
      obtain ⟨p,hp,h⟩ := spare d hd
      refine mem_biUnion.mpr ⟨p,hp,mem_sdiff.mpr ⟨hd,?_⟩⟩
      intro hi
      obtain ⟨v,hv,e⟩ := mem_image.mp hi
      exact h v hv e
    · obtain ⟨p,hp⟩ := hne
      have lt := card_lt_card (ssubset_of_subset_of_ne ht eq)
      have hi : ((anchors G O p).image c).card ≤ 1 := card_image_le.trans (cap p (ht hp))
      have h := le_card_sdiff ((anchors G O p).image c) (range 5)
      rw [card_range] at h
      exact (show T.card ≤ (L p).card from by unfold L; omega).trans
        (card_le_card (fun _ hv => mem_biUnion.mpr ⟨p,hp,hv⟩))
  obtain ⟨f,hf,inj⟩ := Hyper.clique_sdr hall
  have safe : ∀ a ∈ P, ∀ b ∈ O, G.Adj a b → f a ≠ c b := by
    intro a h b g e he
    exact (mem_sdiff.mp (hf a h)).2 (mem_image.mpr ⟨b,mem_anchors.mpr ⟨g,e⟩,he.symm⟩)
  refine ⟨fun v => if v ∈ P then f v else c v, ?_, ?_⟩
  · intro a h
    by_cases b : a ∈ P
    · simpa only [b,ite_true] using mem_range.mp (mem_sdiff.mp (hf _ b)).1
    · simpa only [b,ite_false] using hc a ((mem_union.mp h).resolve_left b)
  · intro a h b g e
    by_cases u : a ∈ P <;> by_cases v : b ∈ P <;> simp only [u,v,ite_true,ite_false]
    · exact fun he => e.ne (inj u v he)
    · exact safe _ u _ ((mem_union.mp g).resolve_left v) e
    · exact (safe _ v _ ((mem_union.mp h).resolve_left u) e.symm).symm
    · exact ha _ ((mem_union.mp h).resolve_left u) _ ((mem_union.mp g).resolve_left v) e

/-- Failure forces the same colour at every exterior endpoint. -/
theorem row_failure {c : V → ℕ} (hc : ∀ a ∈ O, c a < 5)
    (ha : ∀ a ∈ O, ∀ b ∈ O, G.Adj a b → c a ≠ c b)
    (size : P.card = 5) (cap : ∀ p ∈ P, degIn G O p ≤ 1)
    (hn : ¬ ColOn G (P ∪ O) 5) :
    ∃ d, ∀ p ∈ P, (anchors G O p).Nonempty ∧ ∀ x ∈ anchors G O p, c x = d := by
  by_contra! no
  apply hn
  apply row_extension hc ha size cap
  intro d _
  obtain ⟨p,hp,h⟩ := no d
  refine ⟨p,hp,fun x hx he => ?_⟩
  have u : ∀ v ∈ anchors G O p, c v = d := by
    intro v hv
    rw [card_le_one.mp (cap p hp) _ hv _ hx,he]
  grind [Finset.Nonempty]

structure UniqueSix (G : SimpleGraph V) [DecidableRel G.Adj] (J Q : Finset V) : Prop where
  sub : Q ⊆ J
  six : G.IsNClique 6 Q
  uniq : ∀ R ⊆ J, G.IsNClique 6 R → R = Q
  delta : ∀ x ∈ J, degIn G J x ≤ 6
  col : ColOn G (J \ Q) 5

namespace UniqueSix

theorem cap (h : UniqueSix G J Q) (hx : x ∈ Q) : degIn G (J \ Q) x ≤ 1 := by
  have h₀ := degIn_union (G := G) (disjoint_sdiff (s := Q) (t := J)) x
  rw [union_sdiff_of_subset h.sub] at h₀
  have := h.delta x (h.sub hx)
  have := clique_deg h.six hx
  omega

theorem fail (h : UniqueSix G J Q) (hr : r ∈ Q) (hn : r ∉ removable G J 5)
    {c : V → ℕ} (hc : ∀ a ∈ J \ Q, c a < 5)
    (ha : ∀ a ∈ J \ Q, ∀ b ∈ J \ Q, G.Adj a b → c a ≠ c b) :
    ∃ d, ∀ p ∈ Q.erase r, (anchors G (J \ Q) p).Nonempty ∧
      ∀ x ∈ anchors G (J \ Q) p, c x = d := by
  have size := card_erase_add_one hr
  have := h.six.card_eq
  apply row_failure hc ha (by omega) (fun p hp => h.cap (mem_erase.mp hp).2)
  intro hcol
  apply hn
  refine mem_removable.mpr ⟨h.sub hr,hcol.mono ?_⟩
  intro v hv
  simp only [mem_erase,mem_union,mem_sdiff] at *
  tauto

theorem other_endpoint (h : UniqueSix G J Q) (hr : r ∈ Q) (hx : x ∈ J \ Q) :
    ∃ b ∈ Q.erase r, ¬ G.Adj b x := by
  by_contra! hn
  have h5 : G.IsNClique 5 (Q.erase r) := by
    refine ⟨fun a ha b hb => h.six.isClique (mem_erase.mp ha).2 (mem_erase.mp hb).2,?_⟩
    have := card_erase_add_one hr
    have := h.six.card_eq
    omega
  have e := h.uniq (insert x (Q.erase r))
    (insert_subset_iff.mpr ⟨(mem_sdiff.mp hx).1,(erase_subset ..).trans h.sub⟩)
    (h5.insert (fun b hb => (hn b hb).symm))
  exact (mem_sdiff.mp hx).2 (e ▸ mem_insert_self ..)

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
    obtain ⟨g,g1,g2,ng⟩ := m.inequality (h.col.mono sdiff_subset) hcut (mem_anchors.mp hv).1 ne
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
      sum_le_sum (fun _ hp => degIn_pos_iff.mpr (h.links_retained m hr hn hp))
    _ ≤ _ := links_mono G (erase_subset ..) Subset.rfl

end UniqueSix
end BK9.Reverse

end

/-! ## Reverse.Supply -/

section
/-! Removable vertices and tight components used in §§1, 7 and 8. -/
open Finset
namespace BK9.Reverse
open K6Free

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {J Q : Finset V} {x y z : V} {k : ℕ}

theorem unique_swap {c : V → ℕ} (hc : ∀ a ∈ J.erase y, c a < k)
    (ha : ∀ a ∈ J.erase y, ∀ b ∈ J.erase y, G.Adj a b → c a ≠ c b)
    (hx : x ∈ anchors G J y)
    (hu : ∀ b ∈ anchors G J y, c b = c x → b = x) : x ∈ removable G J k := by
  have he := mem_erase_of_mem_anchors hx
  refine mem_removable.mpr ⟨(mem_erase.mp he).2, ?_⟩
  let f := Function.update c y (c x)
  have eq : ∀ a ∈ J.erase x, G.Adj y a → f y ≠ f a := by
    intro a h e
    simp only [f,Function.update_self,Function.update_of_ne e.ne']
    exact fun hh => (mem_erase.mp h).1 (hu _ (mem_anchors.mpr ⟨(mem_erase.mp h).2,e⟩) hh.symm)
  refine ⟨f,?_,?_⟩
  · intro a h
    by_cases a' : a = y
    · subst a; simpa [f] using hc _ he
    · simpa [f,a'] using hc a (mem_erase.mpr ⟨a',(mem_erase.mp h).2⟩)
  · intro a h b g e
    by_cases a' : a = y
    · subst a; exact eq b g e
    by_cases b' : b = y
    · subst b; exact (eq a h e.symm).symm
    simpa [f,a',b'] using ha a (mem_erase.mpr ⟨a',(mem_erase.mp h).2⟩)
      b (mem_erase.mpr ⟨b',(mem_erase.mp g).2⟩) e

theorem low_propagates (hn : ¬ ColOn G J k) (hy : y ∈ removable G J k)
    (hd : degIn G J y ≤ k) (hx : x ∈ J) (e : G.Adj y x) : x ∈ removable G J k :=
  mem_removable.mpr ⟨hx,colOn_erase_of_adj hn (mem_removable.mp hy).2 hd hx e⟩

/-- An erasure with one extra neighbour leaves at most two neighbours
that cannot be erased. If there are two, they are nonadjacent. -/
theorem missed_pair (hn : ¬ ColOn G J k) (hy : y ∈ removable G J k)
    (hd : degIn G J y ≤ k+1) (hx : x ∈ anchors G J y \ removable G J k)
    (hz : z ∈ anchors G J y \ removable G J k) (hne : x ≠ z) :
    ¬ G.Adj x z ∧ ∀ b ∈ anchors G J y \ removable G J k, b = x ∨ b = z := by
  have eq : degIn G J y = k+1 := by
    by_contra ne
    obtain ⟨a,b⟩ := mem_sdiff.mp hx
    exact b (low_propagates hn hy (by omega) (mem_anchors.mp a).1 (mem_anchors.mp a).2)
  obtain ⟨c,hc,ha⟩ := (mem_removable.mp hy).2
  have dup : ∀ b ∈ anchors G J y \ removable G J k,
      ∃ w ∈ anchors G J y, w ≠ b ∧ c w = c b := by
    intro b hb
    obtain ⟨a,g⟩ := mem_sdiff.mp hb
    by_contra! h
    exact g (unique_swap hc ha a fun w hw e => Classical.byContradiction fun ne => h _ hw ne e)
  have a := (mem_sdiff.mp hx).1
  have b := (mem_sdiff.mp hz).1
  obtain ⟨e,h⟩ := repeat_unique eq (image_anchors_eq_range hn hc ha) a b hne (dup x hx) (dup z hz)
  exact ⟨fun ad => ha _ (mem_erase_of_mem_anchors a) _ (mem_erase_of_mem_anchors b) ad e,
    fun w h' => h w (mem_sdiff.mp h').1 (dup w h')⟩

theorem rem_neighbors (hn : ¬ ColOn G J k) (hy : y ∈ removable G J k)
    (hd : degIn G J y = k+1) : k-1 ≤ degIn G (removable G J k) y := by
  let B := anchors G J y \ removable G J k
  have bound : B.card ≤ 2 := by
    by_contra! hlt
    obtain ⟨a,ha,b,hb,d,hd',_,h1,h2⟩ := two_lt_card.mp hlt
    exact ((missed_pair hn hy hd.le ha hb (by grind)).2 d hd').elim h1.symm h2.symm
  have e : anchors G J y ∩ removable G J k = anchors G (removable G J k) y := by
    ext; simp only [mem_inter,mem_anchors,mem_removable]; tauto
  have h := card_sdiff_add_card_inter (anchors G J y) (removable G J k)
  rw [e] at h
  unfold B at bound
  unfold degIn at *
  omega

theorem six_removable (hn : ¬ ColOn G J 5) (hy : y ∈ removable G J 5)
    (hd : degIn G J y ≤ 6) (hs : Q ⊆ J) (hq : G.IsNClique 6 Q) :
    (Q \ removable G J 5).card ≤ 1 := by
  have hyq : y ∈ Q := by
    by_contra h
    have hm : Q ⊆ J.erase y := by
      intro z hz; exact mem_erase.mpr ⟨by grind,hs hz⟩
    obtain ⟨c,hc,ha⟩ := (mem_removable.mp hy).2
    have a : Set.MapsTo c Q (range 5) := fun v hv => mem_range.mpr (hc v (hm hv))
    have b : Set.InjOn c Q := by
      intro v hv w hw eq
      by_contra ne
      exact ha v (hm hv) w (hm hw) (hq.isClique hv hw ne) eq
    have hc' := card_le_card_of_injOn c a b
    rw [hq.card_eq,card_range] at hc'
    omega
  have a : Q \ removable G J 5 ⊆ anchors G J y \ removable G J 5 := by
    intro w hw
    obtain ⟨b,c⟩ := mem_sdiff.mp hw
    exact mem_sdiff.mpr ⟨mem_anchors.mpr ⟨hs b,hq.isClique hyq b (by grind)⟩,c⟩
  apply card_le_one.mpr
  intro v hv w hw
  by_contra ne
  exact (missed_pair hn hy hd (a hv) (a hw) ne).1
    (hq.isClique (mem_sdiff.mp hv).1 (mem_sdiff.mp hw).1 ne)

theorem UniqueSix.nonremovable_bounds {r : V} {X : Finset (Finset V)} (h : UniqueSix G J Q) (m : Marks G (J \ Q) X)
    (hn : ¬ ColOn G J 5) (hy : y ∈ removable G J 5)
    (hs : r ∈ Q) (hr : r ∉ removable G J 5) :
    5 ≤ links G Q (keep (J \ Q) X) ∧ 5 ≤ (Q ∩ removable G J 5).card := by
  have a := six_removable hn hy (h.delta _ (mem_removable.mp hy).1) h.sub h.six
  have b := card_sdiff_add_card_inter Q (removable G J 5)
  have := h.six.card_eq
  exact ⟨h.five_links m hs hr,by omega⟩
end BK9.Reverse

end

/-! ## Reverse.Trace -/

section
/-! Local comparison of A-089's two choices at the unique six-clique.
Instead of a second optimisation kernel, use the score on J including
the six-clique. It differs from twice B in the note by a constant ten. -/
open Finset
namespace BK9.Reverse
open K6Free

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q P L J : Finset V} {X Y Z : Finset (Finset V)} {r x : V}

def Hit (Q P : Finset V) : Prop := ¬ Disjoint Q P

/-- Only the intersection consequence of A-045 needed for comparing scores. -/
def Parts (G : SimpleGraph V) : Prop :=
  ∀ A B C, G.IsNClique 6 A → G.IsNClique 6 B → G.IsNClique 6 C →
    Hit A B → Hit B C → Hit A C

theorem even_edges (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V) :
    e2 G Q % 2 = 0 := by
  induction Q using Finset.induction_on with
  | empty => simp [e2]
  | @insert v T hn ih => rw [e2_insert hn]; omega

theorem even_score (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V) (X : Finset (Finset V)) :
    score G Q X % 2 = 0 := by
  unfold score
  have := even_edges G (keep Q X)
  omega

omit [DecidableRel G.Adj] in
theorem unique_minus (a : G.IsNClique 6 Q) (hr : r ∈ Q) : G.IsNClique 5 (Q.erase r) := by
  refine ⟨fun _ h _ g => a.isClique (mem_erase.mp h).2 (mem_erase.mp g).2,?_⟩
  have := card_erase_add_one hr
  have := a.card_eq
  omega

structure Whole (G : SimpleGraph V) [DecidableRel G.Adj] (J Q : Finset V) : Prop
    extends UniqueSix G J Q where
  parts : Parts G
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
    score G (J.erase r) (insert (Q.erase r) X) = score G (J \ Q) X + 24 := by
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
end BK9.Reverse

end

/-! ## Reverse.Essential -/

section
/-! Essential omissions and both extremal retained sets (A-089 §4). -/
open Finset
namespace BK9.Reverse
open K6Free

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q P J D : Finset V} {X Y Z W : Finset (Finset V)} {r y : V}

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

theorem keep_anti (J : Finset V) (s : X ⊆ Y) : keep J Y ⊆ keep J X := by
  intro z hz
  obtain ⟨a,b⟩ := mem_sdiff.mp hz
  exact mem_sdiff.mpr ⟨a,fun h => b (mem_cut.mpr (by
    obtain ⟨P,hp,hz⟩ := mem_cut.mp h
    exact ⟨P,s hp,hz⟩))⟩

def essential (G : SimpleGraph V) [DecidableRel G.Adj] (J Q : Finset V)
    (X : Finset (Finset V)) := Q.filter (fun r => 0 < degIn G (keep (J \ Q) X) r)

@[simp] theorem mem_essential :
    r ∈ essential G J Q X ↔ r ∈ Q ∧ 0 < degIn G (keep (J \ Q) X) r := mem_filter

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
  have := a.toUniqueSix.five_links o hr hn
  omega

theorem all_omit (a : Whole G J Q) (o : Marks G (J \ Q) Z) (b : Peak G J X)
    (lt : score G J X < score G (J \ Q) Z + 40) : Q ⊆ removable G J 5 :=
  fun _ hr => Classical.byContradiction fun hn => lt.not_ge (a.heavy o b hr hn)

theorem many (a : Whole G J Q) (o : Marks G (J \ Q) Z) (b : Peak G J X)
    (hn : ¬ ColOn G J 5) (hy : y ∈ removable G J 5)
    (gt : score G (J \ Q) Z + 34 < score G J X) :
    3 ≤ (essential G J Q X ∩ removable G J 5).card := by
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
  have := even_score G J X
  have := even_score G J Y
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
    (gt : score G (J \ Q) Z + 34 < score G J X) (hr : r ∈ essential G J Q X) :
    Marks G (J.erase r) Y := by
  have h := (mem_essential.mp hr).1
  have cap : ∀ W, Nodes G (J.erase r) W → score G (J.erase r) W + 12 ≤ score G J X := by
    intro W n
    rcases a.cases_nodes h n with nw|⟨T,nt,rfl⟩
    · exact a.essential_upper b hr nw
    rw [a.deleteScore h nt]
    have := o.best _ nt
    have := even_score G J X
    have := even_score G (J \ Q) Z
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
end BK9.Reverse

end

/-! ## Reverse.Releases -/

section
/-! The three cases B<A, B=A, B>A for the unique six-clique. -/
open Finset
namespace BK9.Reverse
open K6Free
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q P J D : Finset V} {X Y Z W : Finset (Finset V)} {r y : V}

theorem Marks.eq (m : Marks G J X) (n : Marks G J Y) : X = Y :=
  Subset.antisymm (m.le n.toPeak) (n.le m.toPeak)

namespace Whole

theorem drop (a : Whole G J Q) (o : Marks G (J \ Q) Z) (b : Inner G J X)
    (hr : r ∈ Q) (le : score G J X ≤ score G (J \ Q) Z + 34)
    (ok : score G J X < score G (J \ Q) Z + 34 ∨ r ∈ essential G J Q X) :
    Marks G (J.erase r) (insert (Q.erase r) Z) := by
  have low : ∀ W, Nodes G (J \ Q) W →
      score G (J.erase r) W < score G (J \ Q) Z + 24 := by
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
    (hr : r ∈ Q) (eq : score G J X = score G (J \ Q) Z + 34)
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
    (hr : r ∈ Q) (eq : score G J X = score G (J \ Q) Z + 34)
    (hn : r ∉ essential G J Q X) (m : Marks G (J.erase r) Y) :
    (keep (J \ Q) Z).card < (keep (J.erase r) Y).card ∧
    score G (J.erase r) Y = score G (J \ Q) Z + 24 := by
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
    (hy : y ∈ Q) (eq : score G J X = score G (J \ Q) Z + 34)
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
    (p : Marks G J W) (gt : score G (J \ Q) Z + 34 < score G J X)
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

theorem Best.change [Fintype V] (m : Best G D X) (sp : MaxSplit G J) (n : Marks G J Y)
    (eq : score G J Y = score G D X) (sz : (keep J Y).card = (keep D X).card) :
    Best G J Y := by
  refine ⟨sp,n,fun F Z a b => eq.le.trans (m.minScore F Z a b),fun F Z a b e => ?_⟩
  exact sz.le.trans (m.minKeep F Z a b (e.trans eq))

end BK9.Reverse

end
