import Reverse.Split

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
