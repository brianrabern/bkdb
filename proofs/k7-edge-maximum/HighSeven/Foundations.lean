import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Tactic
import Mathlib.Logic.Relation

/-! ## BK9.Basic -/

section
/-!
# The statement, counterexamples, and colourings of vertex subsets

* `Statement` is the statement the project aims at.  It is a definition, **not** a theorem here.
* `Mule` is a counterexample with fewest vertices and, among those, most edges.
* `ColOn G H k` says that `G[H]` is `k`-colourable, phrased with colours in `ℕ` so that no
  subtypes are needed; `colOn_iff` connects it to Mathlib's `Colorable`.
* `Crit G k H` says that `G[H]` is not `k`-colourable but loses this on deleting any vertex.
  (In the notes: "vertex-critical `(k+1)`-chromatic".)
-/

open Finset

namespace BK9

/-- Borodin–Kostochka at `Δ = 9`: maximum degree at most 9 and no `K₉` give an 8-colouring. -/
def Statement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v ≤ 9) → G.CliqueFree 9 → G.Colorable 8

/-- `G` refutes `Statement`. -/
structure Counterexample {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Prop where
  degree_le : ∀ v, G.degree v ≤ 9
  cliqueFree : G.CliqueFree 9
  not_colorable : ¬ G.Colorable 8

/-- A counterexample with fewest vertices and, among those, most edges ("9-mule" in the notes). -/
structure Mule {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Prop extends Counterexample G where
  fewest : ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
    Counterexample H → Fintype.card V ≤ Fintype.card W
  most : ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
    Counterexample H → H.edgeFinset.card ≤ G.edgeFinset.card

/-- If `Statement` fails, a mule exists. -/
theorem exists_mule (h : ¬ Statement) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V)
      (_ : DecidableRel G.Adj), Mule G := by
  classical
  let P : ℕ → Prop := fun n => ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
    (G : SimpleGraph V) (_ : DecidableRel G.Adj), Counterexample G ∧ Fintype.card V = n
  have hP : ∃ n, P n := by
    unfold Statement at h
    push Not at h
    obtain ⟨V, i1, i2, G, i3, h1, h2, h3⟩ := h
    exact ⟨_, V, i1, i2, G, i3, ⟨h1, h2, h3⟩, rfl⟩
  obtain ⟨V, i1, i2, G₀, i3, hG₀, hcard⟩ := Nat.find_spec hP
  let Q : ℕ → Prop := fun m => ∃ (G : SimpleGraph V) (_ : DecidableRel G.Adj),
    Counterexample G ∧ G.edgeFinset.card = m
  have hbound : ∀ m, Q m → m ≤ (Fintype.card V).choose 2 := by
    rintro m ⟨G, i, -, rfl⟩
    exact G.card_edgeFinset_le_card_choose_two
  have hQ : ∃ m, Q m := ⟨_, G₀, i3, hG₀, rfl⟩
  obtain ⟨m₀, hm₀⟩ := hQ
  have hspec := Nat.findGreatest_spec (P := Q) (hbound m₀ hm₀) hm₀
  obtain ⟨G, i4, hG, hm⟩ := hspec
  refine ⟨V, i1, i2, G, i4, hG, ?_, ?_⟩
  · intro W _ _ H _ hH
    rw [hcard]
    exact Nat.find_min' hP ⟨W, inferInstance, inferInstance, H, inferInstance, hH, rfl⟩
  · intro H _ hH
    rw [hm]
    have hq : Q H.edgeFinset.card := ⟨H, _, hH, rfl⟩
    exact Nat.le_findGreatest (hbound _ hq) hq

/-! ### Colouring a set of vertices -/

section ColOn

variable {V : Type*} (G : SimpleGraph V)

/-- `G[H]` has a proper colouring with the colours `0, …, k - 1`. -/
def ColOn (H : Finset V) (k : ℕ) : Prop :=
  ∃ c : V → ℕ, (∀ v ∈ H, c v < k) ∧ ∀ u ∈ H, ∀ v ∈ H, G.Adj u v → c u ≠ c v

theorem colOn_iff (H : Finset V) (k : ℕ) :
    ColOn G H k ↔ (G.induce (↑H : Set V)).Colorable k := by
  classical
  constructor
  · rintro ⟨c, hk, hc⟩
    refine ⟨SimpleGraph.Coloring.mk (fun v => ⟨c v.1, hk v.1 v.2⟩) ?_⟩
    intro u v huv heq
    exact hc u.1 u.2 v.1 v.2 huv (congrArg Fin.val heq)
  · rintro ⟨f⟩
    refine ⟨fun v => if h : v ∈ H then (f ⟨v, h⟩).val else 0, ?_, ?_⟩
    · intro v hv
      simp only [hv, dite_true]
      exact (f ⟨v, hv⟩).isLt
    · intro u hu v hv huv
      simp only [hu, hv, dite_true]
      intro heq
      have hadj : (G.induce (↑H : Set V)).Adj ⟨u, hu⟩ ⟨v, hv⟩ := huv
      exact f.valid hadj (Fin.ext heq)

theorem colOn_univ_iff [Fintype V] (k : ℕ) : ColOn G univ k ↔ G.Colorable k := by
  constructor
  · rintro ⟨c, hk, hc⟩
    refine ⟨SimpleGraph.Coloring.mk (fun v => ⟨c v, hk v (mem_univ v)⟩) ?_⟩
    intro u v huv heq
    exact hc u (mem_univ u) v (mem_univ v) huv (congrArg Fin.val heq)
  · rintro ⟨f⟩
    exact ⟨fun v => (f v).val, fun v _ => (f v).isLt,
      fun u _ v _ huv heq => f.valid huv (Fin.ext heq)⟩

variable {G}

theorem ColOn.mono {H H' : Finset V} {k : ℕ} (h : ColOn G H' k) (hs : H ⊆ H') : ColOn G H k := by
  obtain ⟨c, hk, hc⟩ := h
  exact ⟨c, fun v hv => hk v (hs hv), fun u hu v hv => hc u (hs hu) v (hs hv)⟩

variable (G) in
/-- `G[H]` is not `k`-colourable, but `G[H] - v` is for every `v ∈ H`. -/
def Crit [DecidableEq V] (k : ℕ) (H : Finset V) : Prop :=
  ¬ ColOn G H k ∧ ∀ v ∈ H, ColOn G (H.erase v) k

/-- Every set that is not `k`-colourable contains a critical one. -/
theorem exists_crit [DecidableEq V] {k : ℕ} (D : Finset V) (hD : ¬ ColOn G D k) :
    ∃ H ⊆ D, Crit G k H := by
  induction D using Finset.strongInduction with
  | H D ih =>
    by_cases h : ∀ v ∈ D, ColOn G (D.erase v) k
    · exact ⟨D, Subset.rfl, hD, h⟩
    · push Not at h
      obtain ⟨v, hv, hcol⟩ := h
      obtain ⟨H, hH, hcrit⟩ := ih _ (erase_ssubset hv) hcol
      exact ⟨H, hH.trans (erase_subset _ _), hcrit⟩

end ColOn

/-! ### Degrees into a set -/

section DegIn

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The neighbours of `v` inside `J` ("anchors" when `J` is the chosen independent set). -/
def anchors (J : Finset V) (v : V) : Finset V := J.filter (G.Adj v)

/-- The number of neighbours of `v` inside `J`. -/
def degIn (J : Finset V) (v : V) : ℕ := (anchors G J v).card

variable {G}

omit [DecidableEq V] in
@[simp] theorem mem_anchors {J : Finset V} {v u : V} :
    u ∈ anchors G J v ↔ u ∈ J ∧ G.Adj v u := by
  simp [anchors]

omit [DecidableEq V] in
theorem degIn_mono {J K : Finset V} (h : J ⊆ K) (v : V) : degIn G J v ≤ degIn G K v :=
  card_le_card (filter_subset_filter _ h)

theorem degIn_union {J K : Finset V} (h : Disjoint J K) (v : V) :
    degIn G (J ∪ K) v = degIn G J v + degIn G K v := by
  unfold degIn anchors
  rw [filter_union, card_union_of_disjoint (disjoint_filter_filter h)]

omit [DecidableEq V] in
theorem degIn_univ [Fintype V] (v : V) : degIn G univ v = G.degree v := by
  unfold degIn anchors
  rw [← G.card_neighborFinset_eq_degree]
  congr 1
  ext u
  simp

omit [DecidableEq V] in
theorem degIn_le_degree [Fintype V] (J : Finset V) (v : V) : degIn G J v ≤ G.degree v := by
  rw [← degIn_univ]
  exact degIn_mono (subset_univ J) v

omit [DecidableEq V] in
theorem degIn_pos_iff {J : Finset V} {v : V} : 0 < degIn G J v ↔ ∃ u ∈ J, G.Adj v u := by
  unfold degIn
  rw [card_pos]
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨u, (mem_anchors.mp hu).1, (mem_anchors.mp hu).2⟩
  · rintro ⟨u, hu, h⟩
    exact ⟨u, mem_anchors.mpr ⟨hu, h⟩⟩

end DegIn

end BK9

end

/-! ## Reverse.Transversal -/

section
/-! B reverse 006 §4. An independent transversal for arbitrary disjoint groups of
size at least twice the conflict degree. An elementary augmenting-set proof
avoids needing the more general hypergraph theorem of C96. -/
open Finset
namespace BK9.Reverse
namespace Choice

variable {V I : Type*} [DecidableEq V] [DecidableEq I]
  (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V) (p : V → I)

/-- A partial independent transversal with precisely the prescribed labels. -/
structure Picks (J : Finset I) (T : Finset V) : Prop where
  sub : T ⊆ P
  inj : Set.InjOn p T
  labels : T.image p = J
  ind : ∀ a ∈ T, ∀ b ∈ T, ¬ G.Adj a b

def blocks (X T : Finset V) := T.filter fun y => ∃ x ∈ X, G.Adj x y

variable {G P p} {X T Y : Finset V} {J : Finset I} {i : I} {x v : V}

omit [DecidableEq V] in
@[simp] theorem mem_blocks : v ∈ blocks G X T ↔ v ∈ T ∧ ∃ a ∈ X, G.Adj a v :=
  mem_filter

omit [DecidableRel G.Adj] in
theorem Picks.add (h : Picks G P p J T) (hx : x ∈ P) (hi : p x ∉ J)
    (hn : ∀ v ∈ T, ¬ G.Adj x v) : Picks G P p (insert (p x) J) (insert x T) := by
  have diff : ∀ a ∈ T, p x ≠ p a := by
    intro a ha he
    apply hi
    rw [← h.labels,he]
    exact mem_image_of_mem _ ha
  refine ⟨insert_subset_iff.mpr ⟨hx,h.sub⟩, ?_, by rw [image_insert,h.labels], ?_⟩
  · intro a ha b hb eq
    rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
    · rfl
    · exact (diff b hb' eq).elim
    · exact (diff a ha' eq.symm).elim
    · exact h.inj ha' hb' eq
  · intro a ha b hb he
    rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
    · exact he.ne rfl
    · exact hn _ hb' he
    · exact hn _ ha' he.symm
    · exact h.ind _ ha' _ hb' he

omit [DecidableRel G.Adj] in
theorem Picks.replace (h : Picks G P p J T) (hx : x ∈ P) (hv : v ∈ T)
    (hi : p x = p v) (hn : ∀ a ∈ T, ¬ G.Adj x a) :
    Picks G P p J (insert x (T.erase v)) := by
  have h' : Picks G P p ((T.erase v).image p) (T.erase v) :=
    ⟨(erase_subset ..).trans h.sub, fun _ ha _ hb =>
       h.inj (mem_erase.mp ha).2 (mem_erase.mp hb).2, rfl,
     fun a ha b hb => h.ind a (mem_erase.mp ha).2 b (mem_erase.mp hb).2⟩
  have hne : p x ∉ (T.erase v).image p := by
    intro hmem
    obtain ⟨a,ha,he⟩ := mem_image.mp hmem
    exact (mem_erase.mp ha).1 (h.inj (mem_erase.mp ha).2 hv (he.trans hi))
  have hr := h'.add hx hne fun a ha => hn a (mem_erase.mp ha).2
  rwa [hi,← image_insert, insert_erase hv,h.labels] at hr

/-- A family of blockers minimal by inclusion, with one witness for that minimum. -/
structure Trap (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V) (p : V → I)
    (J : Finset I) (X Y : Finset V) : Prop where
  sub : X ⊆ P
  size : X.card ≤ Y.card
  wit : ∃ T, Picks G P p J T ∧ blocks G X T = Y
  least : ∀ T, Picks G P p J T → blocks G X T ⊆ Y → Y ⊆ blocks G X T

theorem old_sub (G : SimpleGraph V) [DecidableRel G.Adj] (X T : Finset V) (x : V) :
    blocks G X T ⊆ blocks G (insert x X) T := by
  intro v hv
  obtain ⟨h,a,ha,he⟩ := mem_blocks.mp hv
  exact mem_blocks.mpr ⟨h,a,mem_insert_of_mem ha,he⟩

theorem Trap.augment (h : Trap G P p J X Y) (hno : ¬ ∃ T, Picks G P p (insert i J) T)
    (hi : i ∉ J) (hx : x ∈ P) (hl : p x ∈ insert i (Y.image p))
    (hn : ∀ a ∈ X ∪ Y, ¬ G.Adj a x) [Fintype V] :
    ∃ Z, Trap G P p J (insert x X) Z ∧ Y.card < Z.card := by
  classical
  let F := univ.filter fun T => Picks G P p J T ∧ blocks G X T = Y
  have hF : F.Nonempty := by
    obtain ⟨T,hT⟩ := h.wit
    exact ⟨T,mem_filter.mpr ⟨mem_univ _,hT⟩⟩
  obtain ⟨T,ht,hm⟩ := exists_min_image F (fun R => (blocks G (insert x X) R).card) hF
  obtain ⟨hT,he⟩ := (mem_filter.mp ht).2
  let Z := blocks G (insert x X) T
  have hsub : Y ⊆ Z := he ▸ old_sub G X T x
  have clean : ∀ v ∈ Z, v ∈ Y ↔ ∃ a ∈ X, G.Adj a v := by
    intro v hv
    rw [← he,mem_blocks]
    exact and_iff_right (mem_blocks.mp hv).1
  have more : Y.card < Z.card := by
    by_contra! le
    have eq := eq_of_subset_of_card_le hsub le
    have free : ∀ a ∈ T, ¬ G.Adj x a := by
      intro a ha had
      have hay : a ∈ Y := eq.symm ▸ mem_blocks.mpr ⟨ha,x,mem_insert_self ..,had⟩
      exact hn a (mem_union_right _ hay) had.symm
    rcases mem_insert.mp hl with heq | hmem
    · exact hno ⟨_, by rw [← heq]; exact hT.add hx (heq ▸ hi) free⟩
    obtain ⟨a,ha,hax⟩ := mem_image.mp hmem
    have hat := (mem_blocks.mp (hsub ha)).1
    have hax' : x ≠ a := by
      rintro rfl
      obtain ⟨b,hb,had⟩ := (clean _ (hsub ha)).mp ha
      exact hn b (mem_union_left _ hb) had
    have hless : blocks G X (insert x (T.erase a)) ⊆ Y := by
      intro v hv
      obtain ⟨hv,b,hb,had⟩ := mem_blocks.mp hv
      rcases mem_insert.mp hv with rfl|hv
      · exact (hn b (mem_union_left _ hb) had).elim
      rw [← he]
      exact mem_blocks.mpr ⟨(mem_erase.mp hv).2,b,hb,had⟩
    have hh := (mem_blocks.mp (h.least _ (hT.replace hx hat hax.symm free) hless ha)).1
    exact (mem_insert.mp hh).elim (Ne.symm hax') (notMem_erase a T)
  refine ⟨Z,⟨insert_subset_iff.mpr ⟨hx,h.sub⟩,
    (card_insert_le ..).trans (Nat.succ_le_succ h.size |>.trans more),⟨T,hT,rfl⟩,?_⟩,more⟩
  intro R hR hs
  have old : blocks G X R ⊆ Y := by
    intro v hv
    exact (clean v (hs (old_sub G X R x hv))).mpr (mem_blocks.mp hv).2
  have er := Subset.antisymm old (h.least _ hR old)
  exact (eq_of_subset_of_card_le hs (hm R (mem_filter.mpr ⟨mem_univ _,hR,er⟩))).symm.subset

variable [Fintype V]

theorem domination (hno : ¬ ∃ T, Picks G P p (insert i J) T)
    (hi : i ∉ J) (hyes : ∃ T, Picks G P p J T) :
    ∃ X Y, Trap G P p J X Y ∧
      ∀ x ∈ P, p x ∈ insert i (Y.image p) → ∃ a ∈ X ∪ Y, G.Adj a x := by
  classical
  let F := univ.filter fun t : Finset V × Finset V => Trap G P p J t.1 t.2
  obtain ⟨T,hT⟩ := hyes
  have h0 : Trap G P p J ∅ ∅ :=
    ⟨empty_subset _,le_rfl,⟨T,hT,by ext; simp⟩,fun _ _ _ => empty_subset _⟩
  obtain ⟨⟨X,Y⟩,ht,hm⟩ := exists_max_image F (fun t => t.2.card)
    ⟨(∅,∅), mem_filter.mpr ⟨mem_univ _,h0⟩⟩
  have h : Trap G P p J X Y := (mem_filter.mp ht).2
  refine ⟨X,Y,h,fun x hx hl => ?_⟩
  by_contra! hn
  obtain ⟨Z,hz,hc⟩ := h.augment hno hi hx hl hn
  exact hc.not_ge (hm (insert x X,Z) (mem_filter.mpr ⟨mem_univ _,hz⟩))

/-- A version of the independent transversal theorem with degrees measured
only inside P. The label set need not be finite outside J. -/
theorem transversal {d : ℕ} (hd : 0 < d) (cap : ∀ a ∈ P, degIn G P a ≤ d)
    (sizes : ∀ i ∈ J, 2*d ≤ (P.filter fun x => p x = i).card) :
    ∃ T, Picks G P p J T := by
  classical
  induction J using Finset.induction_on with
  | empty => exact ⟨∅, empty_subset _, by simp, by simp, by simp⟩
  | @insert i J hi ih =>
    by_contra hno
    obtain ⟨X,Y,h,hdom⟩ := domination hno hi (ih (fun j hj => sizes j (mem_insert_of_mem hj)))
    obtain ⟨T,hT,e⟩ := h.wit
    have hY : Y ⊆ T := by rw [← e]; exact filter_subset _ _
    have hsub : Y.image p ⊆ J := hT.labels ▸ image_subset_image hY
    have hni : i ∉ Y.image p := fun hm => hi (hsub hm)
    have hcard : (Y.image p).card = Y.card :=
      card_image_of_injOn (fun _ ha _ hb => hT.inj (hY ha) (hY hb))
    let F := insert i (Y.image p)
    let B := fun j => P.filter fun x => p x = j
    have hdis : (F : Set I).PairwiseDisjoint B := by
      intro j _ k _ hjk
      exact disjoint_left.mpr fun x hx hk =>
        hjk ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hk).2)
    have hcover : F.biUnion B ⊆ (X ∪ Y).biUnion (anchors G P) := by
      intro x hx
      obtain ⟨j,hj,hx⟩ := mem_biUnion.mp hx
      obtain ⟨hp,rfl⟩ := mem_filter.mp hx
      obtain ⟨a,ha,he⟩ := hdom x hp hj
      exact mem_biUnion.mpr ⟨a,ha,mem_anchors.mpr ⟨hp,he⟩⟩
    have hXY := union_subset h.sub (hY.trans hT.sub)
    have hc : F.card * (2*d) ≤ (X ∪ Y).card * d := calc
      _ = ∑ _j ∈ F, 2*d := by simp
      _ ≤ ∑ j ∈ F, (B j).card :=
        sum_le_sum fun j hj => sizes _ (insert_subset_insert i hsub hj)
      _ = (F.biUnion B).card := (card_biUnion hdis).symm
      _ ≤ _ := card_le_card hcover
      _ ≤ _ := card_biUnion_le
      _ ≤ ∑ _a ∈ X ∪ Y, d := sum_le_sum fun a ha => cap a (hXY ha)
      _ = _ := by simp
    have he : F.card = Y.card+1 := (card_insert_of_notMem hni).trans (by rw [hcard])
    rw [he,← Nat.mul_assoc] at hc
    have := Nat.le_of_mul_le_mul_right hc hd
    have := card_union_le X Y
    have := h.size
    omega

/-- The target selection needed for B reverse 006 §4. -/
theorem four_options (cap : ∀ a ∈ P, degIn G P a ≤ 2)
    (sizes : ∀ i ∈ J, 4 ≤ (P.filter fun x => p x = i).card) :
    ∃ T, Picks G P p J T := transversal (d := 2) (by decide) cap sizes

end Choice
end BK9.Reverse

end

/-! ## BK9.Critical -/

section
/-!
# Critical sets: extending colourings from lists, and low vertices

`extend_lists`: a `k`-colouring of `H \ D` extends to `H` as soon as `D` can be coloured from the
lists left over.  For a critical `H` this gives the minimum degree bound, and shows that the
vertices of degree exactly `k` ("low" vertices) induce neither a diamond nor a six-cycle.  These
are the two consequences of Gallai's low-vertex theorem used in finding 12; they are proved here
directly, so Gallai's theorem is not quoted.
-/

open Finset

namespace BK9

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- `D` can be coloured properly from the lists `L`. -/
def ListCol (G : SimpleGraph V) (D : Finset V) (L : V → Finset ℕ) : Prop :=
  ∃ c : V → ℕ, (∀ v ∈ D, c v ∈ L v) ∧ ∀ u ∈ D, ∀ v ∈ D, G.Adj u v → c u ≠ c v

/-- If `G[H \ D]` is `k`-colourable and every list assignment on `D` with
`|L v| + deg_{H \ D}(v) ≥ k` admits a colouring, then `G[H]` is `k`-colourable. -/
theorem extend_lists {H D : Finset V} {k : ℕ} (hc : ColOn G (H \ D) k)
    (hL : ∀ L : V → Finset ℕ, (∀ v ∈ D, k ≤ (L v).card + degIn G (H \ D) v) → ListCol G D L) :
    ColOn G H k := by
  obtain ⟨c, hk, hc⟩ := hc
  let L : V → Finset ℕ := fun v => range k \ (anchors G (H \ D) v).image c
  obtain ⟨d, hdL, hd⟩ := hL L (by
    intro v _
    have h1 : (range k).card - ((anchors G (H \ D) v).image c).card ≤ (L v).card :=
      le_card_sdiff _ _
    have h2 : ((anchors G (H \ D) v).image c).card ≤ degIn G (H \ D) v := card_image_le
    rw [card_range] at h1
    omega)
  have cross : ∀ u ∈ D, ∀ v ∈ H, v ∉ D → G.Adj u v → d u ≠ c v := by
    intro u hu v hv hvD huv heq
    have := (mem_sdiff.mp (hdL u hu)).2
    exact this (mem_image.mpr ⟨v, mem_anchors.mpr ⟨mem_sdiff.mpr ⟨hv, hvD⟩, huv⟩, heq.symm⟩)
  refine ⟨fun v => if v ∈ D then d v else c v, ?_, ?_⟩
  · intro v hv
    by_cases h : v ∈ D
    · simp only [h, ite_true]
      exact mem_range.mp (mem_sdiff.mp (hdL v h)).1
    · simp only [h, ite_false]
      exact hk v (mem_sdiff.mpr ⟨hv, h⟩)
  · intro u hu v hv huv
    by_cases h1 : u ∈ D <;> by_cases h2 : v ∈ D <;> simp only [h1, h2, ite_true, ite_false]
    · exact hd u h1 v h2 huv
    · exact cross u h1 v hv h2 huv
    · exact (cross v h2 u hu h1 huv.symm).symm
    · exact hc u (mem_sdiff.mpr ⟨hu, h1⟩) v (mem_sdiff.mpr ⟨hv, h2⟩) huv

/-- No nonempty subset `D` of a critical set is colourable from all lists of size at least
`k - deg_{H \ D}`. -/
theorem Crit.no_choosable {k : ℕ} {H D : Finset V} (hH : Crit G k H) (hD : D ⊆ H)
    (hne : D.Nonempty)
    (hL : ∀ L : V → Finset ℕ, (∀ v ∈ D, k ≤ (L v).card + degIn G (H \ D) v) → ListCol G D L) :
    False := by
  obtain ⟨v, hv⟩ := hne
  refine hH.1 (extend_lists ((hH.2 v (hD hv)).mono ?_) hL)
  intro u hu
  have := mem_sdiff.mp hu
  exact mem_erase.mpr ⟨fun h => this.2 (h ▸ hv), this.1⟩

/-- Minimum degree of a critical set. -/
theorem Crit.le_degIn {k : ℕ} {H : Finset V} (hH : Crit G k H) {v : V} (hv : v ∈ H) :
    k ≤ degIn G H v := by
  by_contra hlt
  refine hH.no_choosable (D := {v}) (singleton_subset_iff.mpr hv) (singleton_nonempty v) ?_
  intro L hL
  have h1 := hL v (mem_singleton_self v)
  have h2 := degIn_mono (G := G) (sdiff_subset (s := H) (t := {v})) v
  have h3 : 0 < (L v).card := by omega
  obtain ⟨a, ha⟩ := card_pos.mp h3
  refine ⟨fun _ => a, fun u hu => by rw [mem_singleton.mp hu]; exact ha, ?_⟩
  intro u hu w hw huw
  rw [mem_singleton.mp hu, mem_singleton.mp hw] at huw
  exact absurd huw (G.loopless.irrefl v)

/-! ### List-colouring a diamond and a six-cycle -/

theorem exists_notMem_of_card {L F : Finset ℕ} (h : F.card < L.card) : ∃ a ∈ L, a ∉ F :=
  Finset.exists_mem_notMem_of_card_lt_card h

/-- Colours for a diamond `p q r s` (`r`, `s` nonadjacent) from lists of sizes 3, 3, 2, 2. -/
theorem diamond_colors (Lp Lq Lr Ls : Finset ℕ) (hp : 3 ≤ Lp.card) (hq : 3 ≤ Lq.card)
    (hr : 2 ≤ Lr.card) (hs : 2 ≤ Ls.card) :
    ∃ a ∈ Lp, ∃ b ∈ Lq, ∃ c ∈ Lr, ∃ d ∈ Ls, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
  -- it suffices to colour `r`, `s` so that at most one of the two colours matters for `p`
  have fin : ∀ c ∈ Lr, ∀ d ∈ Ls, (Lp ∩ {c, d}).card ≤ 1 ∨ 4 ≤ Lp.card →
      ∃ a ∈ Lp, ∃ b ∈ Lq, ∃ c ∈ Lr, ∃ d ∈ Ls, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
    intro c hc d hd hcd
    obtain ⟨b, hb, hbn⟩ := exists_notMem_of_card (L := Lq) (F := {c, d})
      (lt_of_le_of_lt card_le_two (by omega))
    have hlt : (insert b (Lp ∩ {c, d})).card < Lp.card := by
      have h1 := card_insert_le b (Lp ∩ {c, d})
      have h2 : (Lp ∩ {c, d}).card ≤ 2 := (card_le_card inter_subset_right).trans card_le_two
      omega
    obtain ⟨a, ha, han⟩ := exists_notMem_of_card hlt
    simp only [mem_insert, mem_inter, mem_singleton, not_or, not_and] at han hbn
    exact ⟨a, ha, b, hb, c, hc, d, hd, han.1, (han.2 ha).1, (han.2 ha).2, hbn.1, hbn.2⟩
  by_cases h4 : 4 ≤ Lp.card
  · obtain ⟨c, hc⟩ := card_pos.mp (show 0 < Lr.card by omega)
    obtain ⟨d, hd⟩ := card_pos.mp (show 0 < Ls.card by omega)
    exact fin c hc d hd (Or.inr h4)
  · by_cases hcom : (Lr ∩ Ls).Nonempty
    · obtain ⟨c, hc⟩ := hcom
      refine fin c (mem_inter.mp hc).1 c (mem_inter.mp hc).2 (Or.inl ?_)
      rw [pair_eq_singleton]
      exact (card_le_card inter_subset_right).trans (card_singleton c).le
    · have hdis : Disjoint Lr Ls := by
        rw [Finset.disjoint_iff_inter_eq_empty]; exact not_nonempty_iff_eq_empty.mp hcom
      obtain ⟨e, he, hep⟩ := exists_notMem_of_card (L := Lr ∪ Ls) (F := Lp) (by
        rw [card_union_of_disjoint hdis]; omega)
      rcases mem_union.mp he with he | he
      · obtain ⟨d, hd⟩ := card_pos.mp (show 0 < Ls.card by omega)
        refine fin e he d hd (Or.inl ?_)
        have : Lp ∩ {e, d} ⊆ {d} := by
          intro x hx
          simp only [mem_inter, mem_insert, mem_singleton] at hx ⊢
          rcases hx.2 with rfl | rfl
          · exact absurd hx.1 hep
          · rfl
        exact (card_le_card this).trans (card_singleton d).le
      · obtain ⟨c, hc⟩ := card_pos.mp (show 0 < Lr.card by omega)
        refine fin c hc e he (Or.inl ?_)
        have : Lp ∩ {c, e} ⊆ {c} := by
          intro x hx
          simp only [mem_inter, mem_insert, mem_singleton] at hx ⊢
          rcases hx.2 with rfl | rfl
          · rfl
          · exact absurd hx.1 hep
        exact (card_le_card this).trans (card_singleton c).le

/-- Going round a six-cycle from a vertex whose colour is not in the list of its last neighbour. -/
theorem hexagon_colors_of (L₁ L₂ L₃ L₄ L₅ L₆ : Finset ℕ) (h₂ : 2 ≤ L₂.card) (h₃ : 2 ≤ L₃.card)
    (h₄ : 2 ≤ L₄.card) (h₅ : 2 ≤ L₅.card) (h₆ : 2 ≤ L₆.card)
    (h : ∃ a ∈ L₁, a ∉ L₆) :
    ∃ a₁ ∈ L₁, ∃ a₂ ∈ L₂, ∃ a₃ ∈ L₃, ∃ a₄ ∈ L₄, ∃ a₅ ∈ L₅, ∃ a₆ ∈ L₆,
      a₁ ≠ a₂ ∧ a₂ ≠ a₃ ∧ a₃ ≠ a₄ ∧ a₄ ≠ a₅ ∧ a₅ ≠ a₆ ∧ a₆ ≠ a₁ := by
  obtain ⟨a₁, ha₁, hn⟩ := h
  have nxt : ∀ (L : Finset ℕ) (a : ℕ), 2 ≤ L.card → ∃ b ∈ L, a ≠ b := by
    intro L a hL
    obtain ⟨b, hb, hb'⟩ := exists_notMem_of_card (L := L) (F := {a})
      (by rw [card_singleton]; omega)
    exact ⟨b, hb, fun h => hb' (mem_singleton.mpr h.symm)⟩
  obtain ⟨a₂, ha₂, e₂⟩ := nxt L₂ a₁ h₂
  obtain ⟨a₃, ha₃, e₃⟩ := nxt L₃ a₂ h₃
  obtain ⟨a₄, ha₄, e₄⟩ := nxt L₄ a₃ h₄
  obtain ⟨a₅, ha₅, e₅⟩ := nxt L₅ a₄ h₅
  obtain ⟨a₆, ha₆, e₆⟩ := nxt L₆ a₅ h₆
  exact ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, a₄, ha₄, a₅, ha₅, a₆, ha₆, e₂, e₃, e₄, e₅, e₆,
    fun h => hn (h ▸ ha₆)⟩

/-- A six-cycle is colourable from lists of size at least two. -/
theorem hexagon_colors (L₁ L₂ L₃ L₄ L₅ L₆ : Finset ℕ) (h₁ : 2 ≤ L₁.card) (h₂ : 2 ≤ L₂.card)
    (h₃ : 2 ≤ L₃.card) (h₄ : 2 ≤ L₄.card) (h₅ : 2 ≤ L₅.card) (h₆ : 2 ≤ L₆.card) :
    ∃ a₁ ∈ L₁, ∃ a₂ ∈ L₂, ∃ a₃ ∈ L₃, ∃ a₄ ∈ L₄, ∃ a₅ ∈ L₅, ∃ a₆ ∈ L₆,
      a₁ ≠ a₂ ∧ a₂ ≠ a₃ ∧ a₃ ≠ a₄ ∧ a₄ ≠ a₅ ∧ a₅ ≠ a₆ ∧ a₆ ≠ a₁ := by
  by_cases e1 : L₁ ⊆ L₆
  swap
  · exact hexagon_colors_of _ _ _ _ _ _ h₂ h₃ h₄ h₅ h₆ (not_subset.mp e1)
  by_cases e2 : L₂ ⊆ L₁
  swap
  · obtain ⟨b₁, k₁, b₂, k₂, b₃, k₃, b₄, k₄, b₅, k₅, b₆, k₆, q₁, q₂, q₃, q₄, q₅, q₆⟩ :=
      hexagon_colors_of L₂ L₃ L₄ L₅ L₆ L₁ h₃ h₄ h₅ h₆ h₁ (not_subset.mp e2)
    exact ⟨b₆, k₆, b₁, k₁, b₂, k₂, b₃, k₃, b₄, k₄, b₅, k₅, q₆, q₁, q₂, q₃, q₄, q₅⟩
  by_cases e3 : L₃ ⊆ L₂
  swap
  · obtain ⟨b₁, k₁, b₂, k₂, b₃, k₃, b₄, k₄, b₅, k₅, b₆, k₆, q₁, q₂, q₃, q₄, q₅, q₆⟩ :=
      hexagon_colors_of L₃ L₄ L₅ L₆ L₁ L₂ h₄ h₅ h₆ h₁ h₂ (not_subset.mp e3)
    exact ⟨b₅, k₅, b₆, k₆, b₁, k₁, b₂, k₂, b₃, k₃, b₄, k₄, q₅, q₆, q₁, q₂, q₃, q₄⟩
  by_cases e4 : L₄ ⊆ L₃
  swap
  · obtain ⟨b₁, k₁, b₂, k₂, b₃, k₃, b₄, k₄, b₅, k₅, b₆, k₆, q₁, q₂, q₃, q₄, q₅, q₆⟩ :=
      hexagon_colors_of L₄ L₅ L₆ L₁ L₂ L₃ h₅ h₆ h₁ h₂ h₃ (not_subset.mp e4)
    exact ⟨b₄, k₄, b₅, k₅, b₆, k₆, b₁, k₁, b₂, k₂, b₃, k₃, q₄, q₅, q₆, q₁, q₂, q₃⟩
  by_cases e5 : L₅ ⊆ L₄
  swap
  · obtain ⟨b₁, k₁, b₂, k₂, b₃, k₃, b₄, k₄, b₅, k₅, b₆, k₆, q₁, q₂, q₃, q₄, q₅, q₆⟩ :=
      hexagon_colors_of L₅ L₆ L₁ L₂ L₃ L₄ h₆ h₁ h₂ h₃ h₄ (not_subset.mp e5)
    exact ⟨b₃, k₃, b₄, k₄, b₅, k₅, b₆, k₆, b₁, k₁, b₂, k₂, q₃, q₄, q₅, q₆, q₁, q₂⟩
  -- now `L₅ ⊆ L₄ ⊆ L₃ ⊆ L₂ ⊆ L₁ ⊆ L₆`; two colours of `L₅` alternate
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (show 1 < L₅.card by omega)
  have i4 := e5
  have i3 := i4.trans e4
  have i2 := i3.trans e3
  have i1 := i2.trans e2
  have i6 := i1.trans e1
  exact ⟨a, i1 ha, b, i2 hb, a, i3 ha, b, i4 hb, a, ha, b, i6 hb,
    hab, hab.symm, hab, hab.symm, hab, hab.symm⟩

/-! ### Low vertices of a critical set -/

/-- In `G[H]`, the list left to a vertex of degree `k` is at least its degree inside `D`. -/
theorem low_list {k : ℕ} {H D : Finset V} (hD : D ⊆ H) {v : V} (hv : degIn G H v = k) {l d : ℕ}
    (hl : k ≤ l + degIn G (H \ D) v) (hd : d ≤ degIn G D v) : d ≤ l := by
  have h := degIn_union (G := G) (disjoint_sdiff (s := D) (t := H)) v
  rw [union_sdiff_of_subset hD] at h
  omega

omit [DecidableEq V] in
theorem le_degIn_of_subset {D T : Finset V} {v : V} (hT : T ⊆ D) (hadj : ∀ t ∈ T, G.Adj v t) :
    T.card ≤ degIn G D v :=
  card_le_card fun t ht => mem_anchors.mpr ⟨hT ht, hadj t ht⟩

/-- Four vertices of degree `k` in a `k`-critical set do not induce a diamond. -/
theorem Crit.no_low_diamond {k : ℕ} {H : Finset V} (hH : Crit G k H) {p q r s : V}
    (hmem : ∀ t ∈ ({p, q, r, s} : Finset V), t ∈ H ∧ degIn G H t = k)
    (pq : G.Adj p q) (pr : G.Adj p r) (qr : G.Adj q r) (ps : G.Adj p s) (qs : G.Adj q s)
    (hrs : r ≠ s) : G.Adj r s := by
  by_contra nrs
  have hD : ({p, q, r, s} : Finset V) ⊆ H := fun t ht => (hmem t ht).1
  refine hH.no_choosable hD ⟨p, mem_insert_self _ _⟩ ?_
  intro L hL
  have mp : p ∈ ({p, q, r, s} : Finset V) := by simp
  have mq : q ∈ ({p, q, r, s} : Finset V) := by simp
  have mr : r ∈ ({p, q, r, s} : Finset V) := by simp
  have ms : s ∈ ({p, q, r, s} : Finset V) := by simp
  have kp : 3 ≤ (L p).card := by
    refine low_list hD (hmem p mp).2 (hL p mp) ?_
    have : ({q, r, s} : Finset V).card = 3 := card_eq_three.mpr ⟨q, r, s, qr.ne, qs.ne, hrs, rfl⟩
    rw [← this]
    exact le_degIn_of_subset (by intro t; simp; tauto) (by simp [pq, pr, ps])
  have kq : 3 ≤ (L q).card := by
    refine low_list hD (hmem q mq).2 (hL q mq) ?_
    have : ({p, r, s} : Finset V).card = 3 := card_eq_three.mpr ⟨p, r, s, pr.ne, ps.ne, hrs, rfl⟩
    rw [← this]
    exact le_degIn_of_subset (by intro t; simp; tauto) (by simp [pq.symm, qr, qs])
  have kr : 2 ≤ (L r).card := by
    refine low_list hD (hmem r mr).2 (hL r mr) ?_
    rw [← card_pair pq.ne]
    exact le_degIn_of_subset (by intro t; simp; tauto) (by simp [pr.symm, qr.symm])
  have ks : 2 ≤ (L s).card := by
    refine low_list hD (hmem s ms).2 (hL s ms) ?_
    rw [← card_pair pq.ne]
    exact le_degIn_of_subset (by intro t; simp; tauto) (by simp [ps.symm, qs.symm])
  obtain ⟨a, ha, b, hb, c, hc, d, hd, e1, e2, e3, e4, e5⟩ := diamond_colors _ _ _ _ kp kq kr ks
  obtain ⟨f, fp, fq, fr, fs⟩ : ∃ f : V → ℕ, f p = a ∧ f q = b ∧ f r = c ∧ f s = d :=
    ⟨fun v => if v = p then a else if v = q then b else if v = r then c else d, by simp,
      by simp [pq.ne'], by simp [pr.ne', qr.ne'], by simp [ps.ne', qs.ne', hrs.symm]⟩
  refine ⟨f, ?_, ?_⟩
  · intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · rw [fp]; exact ha
    · rw [fq]; exact hb
    · rw [fr]; exact hc
    · rw [fs]; exact hd
  · intro u hu v hv huv
    simp only [mem_insert, mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd huv (G.loopless.irrefl _)
      | exact absurd huv nrs
      | exact absurd huv.symm nrs
      | simp only [fp, fq, fr, fs]; first | assumption | (apply Ne.symm; assumption)

/-- Six vertices of degree `k` in a `k`-critical set do not induce a six-cycle. -/
theorem Crit.no_low_hexagon {k : ℕ} {H : Finset V} (hH : Crit G k H) {p₁ p₂ p₃ p₄ p₅ p₆ : V}
    (hmem : ∀ t ∈ ({p₁, p₂, p₃, p₄, p₅, p₆} : Finset V), t ∈ H ∧ degIn G H t = k)
    (hnd : [p₁, p₂, p₃, p₄, p₅, p₆].Nodup)
    (a₁ : G.Adj p₁ p₂) (a₂ : G.Adj p₂ p₃) (a₃ : G.Adj p₃ p₄) (a₄ : G.Adj p₄ p₅)
    (a₅ : G.Adj p₅ p₆) (a₆ : G.Adj p₆ p₁)
    (n13 : ¬ G.Adj p₁ p₃) (n14 : ¬ G.Adj p₁ p₄) (n15 : ¬ G.Adj p₁ p₅) (n24 : ¬ G.Adj p₂ p₄)
    (n25 : ¬ G.Adj p₂ p₅) (n26 : ¬ G.Adj p₂ p₆) (n35 : ¬ G.Adj p₃ p₅) (n36 : ¬ G.Adj p₃ p₆)
    (n46 : ¬ G.Adj p₄ p₆) : False := by
  have hD : ({p₁, p₂, p₃, p₄, p₅, p₆} : Finset V) ⊆ H := fun t ht => (hmem t ht).1
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at hnd
  obtain ⟨⟨d12, d13, d14, d15, d16⟩, ⟨d23, d24, d25, d26⟩, ⟨d34, d35, d36⟩, ⟨d45, d46⟩, d56⟩ := hnd
  refine hH.no_choosable hD ⟨p₁, mem_insert_self _ _⟩ ?_
  intro L hL
  have two : ∀ t x y : V, t ∈ ({p₁, p₂, p₃, p₄, p₅, p₆} : Finset V) →
      x ∈ ({p₁, p₂, p₃, p₄, p₅, p₆} : Finset V) → y ∈ ({p₁, p₂, p₃, p₄, p₅, p₆} : Finset V) →
      x ≠ y → G.Adj t x → G.Adj t y → 2 ≤ (L t).card := by
    intro t x y ht hx hy hxy htx hty
    refine low_list hD (hmem t ht).2 (hL t ht) ?_
    rw [← card_pair hxy]
    refine le_degIn_of_subset ?_ ?_
    · intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · exact hx
      · rw [mem_singleton.mp hu]; exact hy
    · intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · exact htx
      · rw [mem_singleton.mp hu]; exact hty
  obtain ⟨c₁, h₁, c₂, h₂, c₃, h₃, c₄, h₄, c₅, h₅, c₆, h₆, e1, e2, e3, e4, e5, e6⟩ :=
    hexagon_colors (L p₁) (L p₂) (L p₃) (L p₄) (L p₅) (L p₆)
      (two p₁ p₂ p₆ (by simp) (by simp) (by simp) d26 a₁ a₆.symm)
      (two p₂ p₁ p₃ (by simp) (by simp) (by simp) d13 a₁.symm a₂)
      (two p₃ p₂ p₄ (by simp) (by simp) (by simp) d24 a₂.symm a₃)
      (two p₄ p₃ p₅ (by simp) (by simp) (by simp) d35 a₃.symm a₄)
      (two p₅ p₄ p₆ (by simp) (by simp) (by simp) d46 a₄.symm a₅)
      (two p₆ p₅ p₁ (by simp) (by simp) (by simp) (Ne.symm d15) a₅.symm a₆)
  obtain ⟨f, f1, f2, f3, f4, f5, f6⟩ : ∃ f : V → ℕ,
      f p₁ = c₁ ∧ f p₂ = c₂ ∧ f p₃ = c₃ ∧ f p₄ = c₄ ∧ f p₅ = c₅ ∧ f p₆ = c₆ :=
    ⟨fun v => if v = p₁ then c₁ else if v = p₂ then c₂ else if v = p₃ then c₃ else
        if v = p₄ then c₄ else if v = p₅ then c₅ else c₆, by simp, by simp [Ne.symm d12],
      by simp [Ne.symm d13, Ne.symm d23], by simp [Ne.symm d14, Ne.symm d24, Ne.symm d34],
      by simp [Ne.symm d15, Ne.symm d25, Ne.symm d35, Ne.symm d45],
      by simp [Ne.symm d16, Ne.symm d26, Ne.symm d36, Ne.symm d46, Ne.symm d56]⟩
  refine ⟨f, ?_, ?_⟩
  · intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [f1]; exact h₁
    · rw [f2]; exact h₂
    · rw [f3]; exact h₃
    · rw [f4]; exact h₄
    · rw [f5]; exact h₅
    · rw [f6]; exact h₆
  · intro u hu v hv huv
    simp only [mem_insert, mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact absurd huv (G.loopless.irrefl _)
      | exact absurd huv (by assumption)
      | exact absurd huv.symm (by assumption)
      | (simp only [f1, f2, f3, f4, f5, f6]
         first | assumption | (apply Ne.symm; assumption))

end BK9

end

/-! ## BK9.Descent -/

section
/-!
# The descent and one exchange

`I` is a maximum independent set of a graph `G` with `Δ ≤ 9` that is not 8-colourable.  A
*descendant* is a set `H` disjoint from `I` with `Crit G 7 H`.

Sources: the main reduction in `findings/01-where-it-stands.md` (steps 1 and 3), and
`findings/10-descendant-exchange.md`, §§1 and 3.

Hitting every `K₈` with `I` is only needed to make `H` free of `K₈`; that clause is `Crit`-free
and is recorded separately as `cliqueFree_of_hits`.
-/

open Finset

namespace BK9

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- `J` is an independent set. -/
def Indep (G : SimpleGraph V) (J : Finset V) : Prop := ∀ a ∈ J, ∀ b ∈ J, ¬ G.Adj a b

/-- `J` is an independent set of maximum size. -/
structure MaxIndep (G : SimpleGraph V) (J : Finset V) : Prop where
  indep : Indep G J
  maximum : ∀ K, Indep G K → K.card ≤ J.card

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem exists_maxIndep [Fintype V] (G : SimpleGraph V) : ∃ J, MaxIndep G J := by
  classical
  obtain ⟨J, hJ, hmax⟩ := (univ.filter fun J : Finset V => Indep G J).exists_max_image card
    ⟨∅, mem_filter.mpr ⟨mem_univ _, fun a ha => absurd ha (notMem_empty a)⟩⟩
  exact ⟨J, (mem_filter.mp hJ).2, fun K hK => hmax K (mem_filter.mpr ⟨mem_univ K, hK⟩)⟩

omit [DecidableRel G.Adj] in
theorem Indep.insert_of {J : Finset V} (hJ : Indep G J) {v : V} (hv : ∀ u ∈ J, ¬ G.Adj v u) :
    Indep G (insert v J) := by
  intro a ha b hb hab
  rcases mem_insert.mp ha with h1 | h1 <;> rcases mem_insert.mp hb with h2 | h2
  · exact hab.ne (h1.trans h2.symm)
  · exact hv b h2 (h1 ▸ hab)
  · exact hv a h1 (h2 ▸ hab.symm)
  · exact hJ a h1 b h2 hab

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem Indep.mono {J K : Finset V} (hJ : Indep G J) (h : K ⊆ J) : Indep G K :=
  fun a ha b hb => hJ a (h ha) b (h hb)

/-- Every vertex outside a maximum independent set has a neighbour in it. -/
theorem MaxIndep.one_le {I : Finset V} (hI : MaxIndep G I) {v : V} (hv : v ∉ I) :
    1 ≤ degIn G I v := by
  by_contra hlt
  have hno : ∀ u ∈ I, ¬ G.Adj v u := fun u hu h =>
    hlt (degIn_pos_iff.mpr ⟨u, hu, h⟩)
  have := hI.maximum _ (hI.indep.insert_of hno)
  rw [card_insert_of_notMem hv] at this
  omega

omit [DecidableRel G.Adj] in
/-- A colouring of the complement of an independent set extends with one more colour. -/
theorem colOn_succ_of_compl {I D : Finset V} (hI : Indep G I) {k : ℕ} (h : ColOn G (D \ I) k) :
    ColOn G D (k + 1) := by
  obtain ⟨c, hk, hc⟩ := h
  refine ⟨fun v => if v ∈ I then k else c v, ?_, ?_⟩
  · intro v hv
    by_cases h : v ∈ I
    · simp [h]
    · simp only [h, ite_false]
      exact (hk v (mem_sdiff.mpr ⟨hv, h⟩)).trans (Nat.lt_succ_self k)
  · intro u hu v hv huv
    by_cases h1 : u ∈ I <;> by_cases h2 : v ∈ I <;> simp only [h1, h2, ite_true, ite_false]
    · exact absurd huv (hI u h1 v h2)
    · exact (hk v (mem_sdiff.mpr ⟨hv, h2⟩)).ne'
    · exact (hk u (mem_sdiff.mpr ⟨hu, h1⟩)).ne
    · exact hc u (mem_sdiff.mpr ⟨hu, h1⟩) v (mem_sdiff.mpr ⟨hv, h2⟩) huv

omit [DecidableRel G.Adj] in
/-- **Descendants exist**: if `G` is not 8-colourable, the complement of any independent set
contains a set `H` with `Crit G 7 H`. -/
theorem exists_descendant [Fintype V] (hG : ¬ G.Colorable 8) {I : Finset V} (hI : Indep G I) :
    ∃ H ⊆ univ \ I, Crit G 7 H := by
  refine exists_crit _ fun h => hG ?_
  rw [← colOn_univ_iff]
  exact colOn_succ_of_compl hI h

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- If `I` meets every 8-clique, a set missing `I` contains no 8-clique. -/
theorem cliqueFree_of_hits {I H : Finset V} (hits : ∀ K, G.IsNClique 8 K → ∃ v ∈ K, v ∈ I)
    (hH : Disjoint H I) : ∀ K ⊆ H, ¬ G.IsNClique 8 K := by
  intro K hK hcl
  obtain ⟨v, hv, hvI⟩ := hits K hcl
  exact Finset.disjoint_left.mp hH (hK hv) hvI

/-! ### Degrees in a descendant -/

section Degrees

variable [Fintype V] {I W : Finset V}

/-- The descendant left when `I` is selected and `W` is the remainder. -/
def rest (I W : Finset V) : Finset V := univ \ (I ∪ W)

@[simp] theorem mem_rest {v : V} : v ∈ rest I W ↔ v ∉ I ∧ v ∉ W := by
  simp [rest]

/-- `deg_G v` splits over `I`, `W` and the descendant. -/
theorem degree_split (hIW : Disjoint I W) (v : V) :
    G.degree v = degIn G I v + degIn G W v + degIn G (rest I W) v := by
  have h : Disjoint (I ∪ W) (rest I W) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    rw [mem_rest] at hx'
    rcases mem_union.mp hx with h | h
    · exact hx'.1 h
    · exact hx'.2 h
  have hu : (I ∪ W) ∪ rest I W = univ := by
    ext x
    simp only [mem_union, mem_rest, mem_univ, iff_true]
    tauto
  rw [← degIn_univ, ← hu, degIn_union h, degIn_union hIW]

/-- In a descendant `H` every vertex has degree 7 or 8; one of degree 8 has degree 9 in `G`,
exactly one neighbour in `I`, and none in the remainder `W`; one of degree 7 has at most two
neighbours in `I`. -/
theorem descendant_degrees (hdeg : ∀ v, G.degree v ≤ 9) (hI : MaxIndep G I) (hIW : Disjoint I W)
    (hH : Crit G 7 (rest I W)) {v : V} (hv : v ∈ rest I W) :
    (degIn G (rest I W) v = 7 ∧ degIn G I v ≤ 2) ∨
    (degIn G (rest I W) v = 8 ∧ G.degree v = 9 ∧ degIn G I v = 1 ∧ degIn G W v = 0) := by
  have h1 := hH.le_degIn hv
  have h2 := hI.one_le (mem_rest.mp hv).1
  have h3 := degree_split (G := G) hIW v
  have h4 := hdeg v
  omega

end Degrees

/-! ### One exchange -/

/-- Replacing `y` by `h`. -/
def exch (I : Finset V) (y h : V) : Finset V := insert h (I.erase y)

theorem card_exch {I : Finset V} {y h : V} (hy : y ∈ I) (hh : h ∉ I) :
    (exch I y h).card = I.card := by
  rw [exch, card_insert_of_notMem (fun t => hh (mem_erase.mp t).2), card_erase_of_mem hy]
  have := card_pos.mpr ⟨y, hy⟩
  omega

/-- A vertex whose only neighbour in `I` is `y` can replace `y`; the result is again a maximum
independent set. -/
theorem MaxIndep.exch {I : Finset V} (hI : MaxIndep G I) {y h : V} (hh : h ∉ I)
    (hy : anchors G I h = {y}) : MaxIndep G (exch I y h) := by
  have hyI : y ∈ I := (mem_anchors.mp (by rw [hy]; exact mem_singleton_self y)).1
  refine ⟨(hI.indep.mono (erase_subset _ _)).insert_of ?_, ?_⟩
  · intro u hu huh
    have : u ∈ anchors G I h := mem_anchors.mpr ⟨(mem_erase.mp hu).2, huh⟩
    rw [hy, mem_singleton] at this
    exact (mem_erase.mp hu).1 this
  · intro K hK
    rw [card_exch hyI hh]
    exact hI.maximum K hK

/-- How the number of selected neighbours changes in an exchange. -/
theorem degIn_exch {I : Finset V} {y h : V} (hy : y ∈ I) (hh : h ∉ I) (v : V) :
    degIn G (exch I y h) v + (if G.Adj v y then 1 else 0) =
      degIn G I v + (if G.Adj v h then 1 else 0) := by
  have h1 : degIn G I v = degIn G (I.erase y) v + (if G.Adj v y then 1 else 0) := by
    unfold degIn anchors
    by_cases hadj : G.Adj v y
    · rw [filter_erase, card_erase_of_mem (mem_filter.mpr ⟨hy, hadj⟩)]
      have := card_pos.mpr ⟨y, mem_filter.mpr ⟨hy, hadj⟩⟩
      simp only [hadj, ite_true]
      omega
    · rw [filter_erase, erase_eq_of_notMem (fun t => hadj (mem_filter.mp t).2)]
      simp [hadj]
  have h2 : degIn G (exch I y h) v = degIn G (I.erase y) v + (if G.Adj v h then 1 else 0) := by
    unfold degIn anchors BK9.exch
    rw [filter_insert]
    by_cases hadj : G.Adj v h
    · rw [ite_eq_left hadj, card_insert_of_notMem
        (fun t => hh (mem_erase.mp (mem_filter.mp t).1).2)]
      simp [hadj]
    · simp [hadj]
  omega

end BK9

end

/-! ## BK9.Reconfiguration -/

section
/-!
# The mobile graph is claw-free (finding 12, §1)

Source: `findings/12-mobile-claws.md`, §1, "A claw-free criterion for a family of independent
sets".

`S` is a family of maximum independent sets of `G` that covers the vertices, is connected under
single replacements inside `S`, in which every outside vertex has at most two neighbours in the
set ("anchors"), and in which a vertex with exactly one anchor can always replace it.  If in every
state the vertices with two anchors induce neither a diamond nor a six-cycle, then `G` has no
induced claw.

Nothing is quoted: the only inputs are the fields of `ExchangeFamily` and the two exclusions.
The two exclusions are what Gallai's theorem supplies in the application.
-/

open Finset

namespace BK9

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- One replacement inside the family `S`. -/
def Step (S : Set (Finset V)) (A B : Finset V) : Prop :=
  B ∈ S ∧ ∃ x ∈ A, ∃ y ∉ A, B = insert y (A.erase x)

/-- Properties 1 and 2 of finding 12, §1. -/
structure ExchangeFamily (S : Set (Finset V)) : Prop where
  indep : ∀ J ∈ S, ∀ a ∈ J, ∀ b ∈ J, ¬ G.Adj a b
  maximum : ∀ J ∈ S, ∀ K : Finset V, (∀ a ∈ K, ∀ b ∈ K, ¬ G.Adj a b) → K.card ≤ J.card
  cover : ∀ v, ∃ J ∈ S, v ∈ J
  connected : ∀ J ∈ S, ∀ K ∈ S, Relation.ReflTransGen (Step S) J K
  atMostTwo : ∀ J ∈ S, ∀ v ∉ J, (anchors G J v).card ≤ 2
  move : ∀ J ∈ S, ∀ v ∉ J, ∀ u, anchors G J v = {u} → insert v (J.erase u) ∈ S

variable {G}

namespace ExchangeFamily

variable {S : Set (Finset V)} (hS : ExchangeFamily G S)
include hS

/-- An outside vertex has an anchor, since the state is a maximum independent set. -/
theorem anchors_pos {J : Finset V} (hJ : J ∈ S) {v : V} (hv : v ∉ J) :
    1 ≤ (anchors G J v).card := by
  by_contra hlt
  have h0 : anchors G J v = ∅ := card_eq_zero.mp (by omega)
  have hno : ∀ u ∈ J, ¬ G.Adj v u := fun u hu h => by
    have : u ∈ anchors G J v := mem_anchors.mpr ⟨hu, h⟩
    simp [h0] at this
  have := hS.maximum J hJ (insert v J) (by
    intro a ha b hb hab
    rcases mem_insert.mp ha with h1 | h1 <;> rcases mem_insert.mp hb with h2 | h2
    · exact hab.ne (h1.trans h2.symm)
    · exact hno b h2 (h1 ▸ hab)
    · exact hno a h1 (h2 ▸ hab.symm)
    · exact hS.indep J hJ a h1 b h2 hab)
  rw [card_insert_of_notMem hv] at this
  omega

/-- A *double* is an outside vertex with two anchors; every other outside vertex is single. -/
theorem single_or_double {J : Finset V} (hJ : J ∈ S) {v : V} (hv : v ∉ J) :
    (∃ u, anchors G J v = {u}) ∨ (anchors G J v).card = 2 := by
  have h1 := hS.anchors_pos hJ hv
  have h2 := hS.atMostTwo J hJ v hv
  rcases Nat.lt_or_ge (anchors G J v).card 2 with h | h
  · exact Or.inl (card_eq_one.mp (by omega))
  · exact Or.inr (by omega)

/-- **Support rule, single/double.** An adjacent single and double share an anchor. -/
theorem single_double_share {J : Finset V} (hJ : J ∈ S) {v w u : V} (hv : v ∉ J) (hw : w ∉ J)
    (hvw : G.Adj v w) (hvu : anchors G J v = {u}) (hw2 : (anchors G J w).card = 2) :
    u ∈ anchors G J w := by
  by_contra hu
  have hJ' := hS.move J hJ v hv u hvu
  have hw' : w ∉ insert v (J.erase u) := by
    simp only [mem_insert, mem_erase, not_or, not_and]
    exact ⟨hvw.ne', fun _ => hw⟩
  have hsub : insert v (anchors G J w) ⊆ anchors G (insert v (J.erase u)) w := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_anchors.mpr ⟨mem_insert_self _ _, hvw.symm⟩
    · have hxJ := mem_anchors.mp hx
      have hxu : x ≠ u := fun h => hu (h ▸ hx)
      exact mem_anchors.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨hxu, hxJ.1⟩), hxJ.2⟩
  have hcard := card_le_card hsub
  rw [card_insert_of_notMem (fun h => hv (mem_anchors.mp h).1), hw2] at hcard
  have := hS.atMostTwo _ hJ' w hw'
  omega

/-- The path argument behind the support rule for two doubles: adjacent doubles with disjoint
supports can never be selected later. -/
theorem no_path_of_disjoint {v w : V} (hvw : G.Adj v w) {K : Finset V} (hvK : v ∈ K) :
    ∀ {J : Finset V}, Relation.ReflTransGen (Step S) J K → J ∈ S → v ∉ J → w ∉ J →
      (anchors G J v).card = 2 → (anchors G J w).card = 2 →
      Disjoint (anchors G J v) (anchors G J w) → False := by
  intro J hpath
  induction hpath using Relation.ReflTransGen.head_induction_on with
  | refl => intro _ hv; exact absurd hvK hv
  | @head J J₁ hstep _ ih =>
    intro hJ hv hw hv2 hw2 hdis
    obtain ⟨hJ₁, x, hxJ, y, hyJ, rfl⟩ := hstep
    -- a double cannot be the incoming vertex
    have key : ∀ t : V, t ∉ J → (anchors G J t).card = 2 → t ∉ insert y (J.erase x) := by
      intro t ht ht2 hmem
      have hsub : anchors G J t ⊆ {x} := by
        intro a ha
        have haJ := mem_anchors.mp ha
        by_contra hax
        have hax' : a ≠ x := fun h => hax (mem_singleton.mpr h)
        exact hS.indep _ hJ₁ t hmem a
          (mem_insert_of_mem (mem_erase.mpr ⟨hax', haJ.1⟩)) haJ.2
      have := card_le_card hsub
      simp at this
      omega
    have hv₁ := key v hv hv2
    have hw₁ := key w hw hw2
    -- supports after the move
    have keep : ∀ t a : V, a ∈ anchors G J t → a ≠ x → a ∈ anchors G (insert y (J.erase x)) t := by
      intro t a ha hax
      have haJ := mem_anchors.mp ha
      exact mem_anchors.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨hax, haJ.1⟩), haJ.2⟩
    have back : ∀ t a : V, a ∈ anchors G (insert y (J.erase x)) t → a = y ∨ a ∈ anchors G J t := by
      intro t a ha
      have h := mem_anchors.mp ha
      rcases mem_insert.mp h.1 with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (mem_anchors.mpr ⟨(mem_erase.mp h1).2, h.2⟩)
    -- a double gaining `y` must lose `x`
    have gain : ∀ t : V, t ∉ insert y (J.erase x) → (anchors G J t).card = 2 →
        y ∈ anchors G (insert y (J.erase x)) t → x ∈ anchors G J t := by
      intro t ht ht2 hy
      by_contra hx
      have hsub : insert y (anchors G J t) ⊆ anchors G (insert y (J.erase x)) t := by
        intro a ha
        rcases mem_insert.mp ha with rfl | ha
        · exact hy
        · exact keep t a ha (fun h => hx (h ▸ ha))
      have h1 := card_le_card hsub
      rw [card_insert_of_notMem (fun h => hyJ (mem_anchors.mp h).1), ht2] at h1
      have := hS.atMostTwo _ hJ₁ t ht
      omega
    have nogain : ∀ t : V, t ∉ insert y (J.erase x) → (anchors G J t).card = 2 →
        x ∉ anchors G J t → (anchors G (insert y (J.erase x)) t).card = 2 := by
      intro t ht ht2 hx
      have hsub : anchors G J t ⊆ anchors G (insert y (J.erase x)) t :=
        fun a ha => keep t a ha (fun h => hx (h ▸ ha))
      have h1 := card_le_card hsub
      have h2 := hS.atMostTwo _ hJ₁ t ht
      omega
    have hdis₁ : Disjoint (anchors G (insert y (J.erase x)) v)
        (anchors G (insert y (J.erase x)) w) := by
      rw [Finset.disjoint_left]
      intro a hav haw
      rcases back v a hav with rfl | h1
      · exact Finset.disjoint_left.mp hdis (gain v hv₁ hv2 hav) (gain w hw₁ hw2 haw)
      · rcases back w a haw with rfl | h2
        · exact hyJ (mem_anchors.mp h1).1
        · exact Finset.disjoint_left.mp hdis h1 h2
    rcases hS.single_or_double hJ₁ hv₁ with ⟨u, hu⟩ | hv2'
    · -- `v` lost an anchor, so `w` did not
      have hxv : x ∈ anchors G J v := by
        by_contra hx
        have := nogain v hv₁ hv2 hx
        rw [hu] at this
        simp at this
      have hxw : x ∉ anchors G J w := Finset.disjoint_left.mp hdis hxv
      have hw2' := nogain w hw₁ hw2 hxw
      have := hS.single_double_share hJ₁ hv₁ hw₁ hvw hu hw2'
      exact Finset.disjoint_left.mp hdis₁ (by rw [hu]; exact mem_singleton_self u) this
    · rcases hS.single_or_double hJ₁ hw₁ with ⟨u, hu⟩ | hw2'
      · have := hS.single_double_share hJ₁ hw₁ hv₁ hvw.symm hu hv2'
        exact Finset.disjoint_left.mp hdis₁ this (by rw [hu]; exact mem_singleton_self u)
      · exact ih hJ₁ hv₁ hw₁ hv2' hw2' hdis₁

/-- **Support rule, double/double.** Adjacent doubles share an anchor. -/
theorem double_double_share {J : Finset V} (hJ : J ∈ S) {v w : V} (hv : v ∉ J) (hw : w ∉ J)
    (hvw : G.Adj v w) (hv2 : (anchors G J v).card = 2) (hw2 : (anchors G J w).card = 2) :
    ∃ u, u ∈ anchors G J v ∧ u ∈ anchors G J w := by
  by_contra hno
  obtain ⟨K, hK, hvK⟩ := hS.cover v
  refine hS.no_path_of_disjoint hvw hvK (hS.connected J hJ K hK) hJ hv hw hv2 hw2 ?_
  rw [Finset.disjoint_left]
  exact fun u h1 h2 => hno ⟨u, h1, h2⟩

/-- Both support rules together: if `w` is double and adjacent to the outside vertex `v`, they
share an anchor. -/
theorem share_of_double {J : Finset V} (hJ : J ∈ S) {v w : V} (hv : v ∉ J) (hw : w ∉ J)
    (hvw : G.Adj v w) (hw2 : (anchors G J w).card = 2) :
    ∃ u, u ∈ anchors G J v ∧ u ∈ anchors G J w := by
  rcases hS.single_or_double hJ hv with ⟨u, hu⟩ | hv2
  · exact ⟨u, by rw [hu]; exact mem_singleton_self u, hS.single_double_share hJ hv hw hvw hu hw2⟩
  · exact hS.double_double_share hJ hv hw hvw hv2 hw2

end ExchangeFamily

/-- An induced claw with centre `z` and leaves `a, b, c`. -/
structure IsClaw (G : SimpleGraph V) (z a b c : V) : Prop where
  za : G.Adj z a
  zb : G.Adj z b
  zc : G.Adj z c
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  nab : ¬ G.Adj a b
  nac : ¬ G.Adj a c
  nbc : ¬ G.Adj b c

namespace IsClaw

omit [DecidableEq V] [DecidableRel G.Adj]

theorem rotate {z a b c : V} (h : IsClaw G z a b c) : IsClaw G z b c a :=
  ⟨h.zb, h.zc, h.za, h.bc, h.ab.symm, h.ac.symm, h.nbc, fun t => h.nab t.symm,
    fun t => h.nac t.symm⟩

theorem swap {z a b c : V} (h : IsClaw G z a b c) : IsClaw G z a c b :=
  ⟨h.za, h.zc, h.zb, h.ac, h.ab, h.bc.symm, h.nac, h.nab, fun t => h.nbc t.symm⟩

end IsClaw

namespace ExchangeFamily

variable {S : Set (Finset V)} (hS : ExchangeFamily G S)
include hS

/-- No state contains two leaves of a claw. -/
theorem no_two_leaves {z a b c : V} (h : IsClaw G z a b c) {J : Finset V} (hJ : J ∈ S)
    (ha : a ∈ J) (hb : b ∈ J) : False := by
  have hz : z ∉ J := fun hz => hS.indep J hJ z hz a ha h.za
  have hsub : ({a, b} : Finset V) ⊆ anchors G J z := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_anchors.mpr ⟨ha, h.za⟩
    · rw [mem_singleton] at hx
      exact mem_anchors.mpr ⟨hx ▸ hb, hx ▸ h.zb⟩
  have hab : ({a, b} : Finset V).card = 2 := card_pair h.ab
  have hz2 := hS.atMostTwo J hJ z hz
  have heq : ({a, b} : Finset V) = anchors G J z := eq_of_subset_of_card_le hsub (by omega)
  have hc : c ∉ J := by
    intro hc
    have : c ∈ ({a, b} : Finset V) := heq ▸ mem_anchors.mpr ⟨hc, h.zc⟩
    simp only [mem_insert, mem_singleton] at this
    rcases this with h1 | h1
    · exact h.ac h1.symm
    · exact h.bc h1.symm
  obtain ⟨u, hu1, hu2⟩ := hS.share_of_double hJ hc hz h.zc.symm (by rw [← heq, hab])
  rw [← heq] at hu2
  have huc := (mem_anchors.mp hu1).2
  simp only [mem_insert, mem_singleton] at hu2
  rcases hu2 with rfl | rfl
  · exact h.nac huc.symm
  · exact h.nbc huc.symm

/-- If one leaf is selected, another leaf is double. -/
theorem leaf_double {z a b c : V} (h : IsClaw G z a b c) {J : Finset V} (hJ : J ∈ S)
    (ha : a ∈ J) : b ∉ J ∧ (anchors G J b).card = 2 := by
  have hb : b ∉ J := fun hb => hS.no_two_leaves h hJ ha hb
  refine ⟨hb, ?_⟩
  rcases hS.single_or_double hJ hb with ⟨u, hu⟩ | h2
  · exfalso
    have hua : a ≠ u := by
      rintro rfl
      have : a ∈ anchors G J b := by rw [hu]; exact mem_singleton_self a
      exact h.nab (mem_anchors.mp this).2.symm
    exact hS.no_two_leaves h (hS.move J hJ b hb u hu)
      (mem_insert_of_mem (mem_erase.mpr ⟨hua, ha⟩)) (mem_insert_self _ _)
  · exact h2

/-- The witness opposite a selected leaf `a`: a selected vertex adjacent to the centre and to the
other two leaves, but not to `a`. -/
theorem exists_witness {z a b c : V} (h : IsClaw G z a b c) {J : Finset V} (hJ : J ∈ S)
    (ha : a ∈ J) : z ∉ J ∧ (anchors G J z).card = 2 ∧
      ∃ x ∈ J, G.Adj z x ∧ G.Adj x b ∧ G.Adj x c ∧ ¬ G.Adj x a ∧ x ≠ a := by
  have hz : z ∉ J := fun hz => hS.indep J hJ z hz a ha h.za
  obtain ⟨hb, hb2⟩ := hS.leaf_double h hJ ha
  obtain ⟨hc, hc2⟩ := hS.leaf_double h.swap hJ ha
  have haz : a ∈ anchors G J z := mem_anchors.mpr ⟨ha, h.za⟩
  obtain ⟨x, hxz, hxb⟩ := hS.share_of_double hJ hz hb h.zb hb2
  obtain ⟨y, hyz, hyc⟩ := hS.share_of_double hJ hz hc h.zc hc2
  have hxa : x ≠ a := by
    rintro rfl; exact h.nab (mem_anchors.mp hxb).2.symm
  have hya : y ≠ a := by
    rintro rfl; exact h.nac (mem_anchors.mp hyc).2.symm
  have hsub : ({a, x} : Finset V) ⊆ anchors G J z := by
    intro t ht
    rcases mem_insert.mp ht with rfl | ht
    · exact haz
    · rw [mem_singleton] at ht; exact ht ▸ hxz
  have hcard : ({a, x} : Finset V).card = 2 := card_pair hxa.symm
  have hz2 := hS.atMostTwo J hJ z hz
  have heq : ({a, x} : Finset V) = anchors G J z := eq_of_subset_of_card_le hsub (by omega)
  have hyx : y = x := by
    have : y ∈ ({a, x} : Finset V) := heq ▸ hyz
    simp only [mem_insert, mem_singleton] at this
    exact this.resolve_left hya
  subst hyx
  have hy := mem_anchors.mp hyz
  exact ⟨hz, by rw [← heq, hcard], y, hy.1, hy.2, (mem_anchors.mp hxb).2.symm,
    (mem_anchors.mp hyc).2.symm, fun hadj => hS.indep J hJ y hy.1 a ha hadj, hya⟩

/-- If the centre of a claw is selected, its leaves are all double. -/
theorem leaf_double_of_centre {z a b c : V} (h : IsClaw G z a b c) {K : Finset V} (hK : K ∈ S)
    (hz : z ∈ K) : a ∉ K ∧ (anchors G K a).card = 2 := by
  have haK : a ∉ K := fun ha => hS.indep K hK z hz a ha h.za
  have hbK : b ∉ K := fun hb => hS.indep K hK z hz b hb h.zb
  refine ⟨haK, ?_⟩
  rcases hS.single_or_double hK haK with ⟨u, hu⟩ | h2
  · exfalso
    have hzu : z = u := by
      have : z ∈ anchors G K a := mem_anchors.mpr ⟨hz, h.za.symm⟩
      rw [hu] at this; exact mem_singleton.mp this
    subst hzu
    have hK' := hS.move K hK a haK z hu
    obtain ⟨-, hb2⟩ := hS.leaf_double h hK' (mem_insert_self _ _)
    have hsub : insert z (anchors G (insert a (K.erase z)) b) ⊆ anchors G K b := by
      intro t ht
      rcases mem_insert.mp ht with rfl | ht
      · exact mem_anchors.mpr ⟨hz, h.zb.symm⟩
      · have ht' := mem_anchors.mp ht
        rcases mem_insert.mp ht'.1 with rfl | h1
        · exact absurd ht'.2.symm h.nab
        · exact mem_anchors.mpr ⟨(mem_erase.mp h1).2, ht'.2⟩
    have hzn : z ∉ anchors G (insert a (K.erase z)) b := by
      intro hmem
      rcases mem_insert.mp (mem_anchors.mp hmem).1 with h1 | h1
      · exact h.za.ne h1
      · exact (mem_erase.mp h1).1 rfl
    have h3 := card_le_card hsub
    rw [card_insert_of_notMem hzn, hb2] at h3
    have := hS.atMostTwo K hK b hbK
    omega
  · exact h2

/-- No two vertices that are double in some state, and lie together with two further doubles in an
induced diamond. -/
def NoDoubleDiamond (_ : ExchangeFamily G S) : Prop :=
  ∀ J ∈ S, ∀ p q r s : V,
    (∀ t ∈ ({p, q, r, s} : Finset V), t ∉ J ∧ (anchors G J t).card = 2) →
    G.Adj p q → G.Adj p r → G.Adj q r → G.Adj p s → G.Adj q s → r ≠ s → G.Adj r s

/-- No six doubles of a state induce a six-cycle `p₁p₂p₃p₄p₅p₆`. -/
def NoDoubleHexagon (_ : ExchangeFamily G S) : Prop :=
  ∀ J ∈ S, ∀ p₁ p₂ p₃ p₄ p₅ p₆ : V,
    (∀ t ∈ ({p₁, p₂, p₃, p₄, p₅, p₆} : Finset V), t ∉ J ∧ (anchors G J t).card = 2) →
    [p₁, p₂, p₃, p₄, p₅, p₆].Nodup →
    G.Adj p₁ p₂ → G.Adj p₂ p₃ → G.Adj p₃ p₄ → G.Adj p₄ p₅ → G.Adj p₅ p₆ → G.Adj p₆ p₁ →
    ¬ G.Adj p₁ p₃ → ¬ G.Adj p₁ p₄ → ¬ G.Adj p₁ p₅ → ¬ G.Adj p₂ p₄ → ¬ G.Adj p₂ p₅ →
    ¬ G.Adj p₂ p₆ → ¬ G.Adj p₃ p₅ → ¬ G.Adj p₃ p₆ → ¬ G.Adj p₄ p₆ → False

/-- Two witnesses of a claw are nonadjacent: in the state selecting the third leaf `a`, an edge
between them completes a diamond of doubles. -/
theorem witnesses_not_adj (hD : hS.NoDoubleDiamond) {z a b c xb xc : V} (h : IsClaw G z a b c)
    (hzb : G.Adj z xb) (hba : G.Adj xb a) (hbc : G.Adj xb c)
    (hzc : G.Adj z xc) (hca : G.Adj xc a) (hcb : G.Adj xc b) (hcc : ¬ G.Adj xc c) :
    ¬ G.Adj xb xc := by
  intro hadj
  obtain ⟨J, hJ, ha⟩ := hS.cover a
  obtain ⟨hz, hz2, -⟩ := hS.exists_witness h hJ ha
  obtain ⟨hb, hb2⟩ := hS.leaf_double h hJ ha
  obtain ⟨hc, hc2⟩ := hS.leaf_double h.swap hJ ha
  -- a vertex seeing the selected leaf `a` and a double leaf missing `a` is double
  have dbl : ∀ x l : V, G.Adj x a → G.Adj x l → ¬ G.Adj l a → l ∉ J →
      (anchors G J l).card = 2 → x ∉ J ∧ (anchors G J x).card = 2 := by
    intro x l hxa hxl hla hl hl2
    have hx : x ∉ J := fun hx => hS.indep J hJ x hx a ha hxa
    refine ⟨hx, ?_⟩
    rcases hS.single_or_double hJ hx with ⟨u, hu⟩ | h2
    · exfalso
      have hau : a = u := by
        have : a ∈ anchors G J x := mem_anchors.mpr ⟨ha, hxa⟩
        rw [hu] at this; exact mem_singleton.mp this
      subst hau
      exact hla (mem_anchors.mp (hS.single_double_share hJ hx hl hxl hu hl2)).2
    · exact h2
  have hxb := dbl xb c hba hbc (fun t => h.nac t.symm) hc hc2
  have hxc := dbl xc b hca hcb (fun t => h.nab t.symm) hb hb2
  have hne : xc ≠ c := by
    rintro rfl; exact h.nbc hcb.symm
  refine hcc (hD J hJ z xb xc c ?_ hzb hzc hadj h.zc hbc hne)
  intro t ht
  simp only [mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨hz, hz2⟩
  · exact hxb
  · exact hxc
  · exact ⟨hc, hc2⟩

/-- **Finding 12, §1.** Under properties 1–3 the graph has no induced claw. -/
theorem clawFree (hD : hS.NoDoubleDiamond) (hH : hS.NoDoubleHexagon) (z a b c : V) :
    ¬ IsClaw G z a b c := by
  intro h
  obtain ⟨Ja, hJa, haJ⟩ := hS.cover a
  obtain ⟨Jb, hJb, hbJ⟩ := hS.cover b
  obtain ⟨Jc, hJc, hcJ⟩ := hS.cover c
  obtain ⟨-, -, xa, -, hza, hab, hac, haa, -⟩ := hS.exists_witness h hJa haJ
  obtain ⟨-, -, xb, -, hzb, hbc, hba, hbb, -⟩ := hS.exists_witness h.rotate hJb hbJ
  obtain ⟨-, -, xc, -, hzc, hca, hcb, hcc, -⟩ := hS.exists_witness h.rotate.rotate hJc hcJ
  have nbc : ¬ G.Adj xb xc := hS.witnesses_not_adj hD h hzb hba hbc hzc hca hcb hcc
  have nca : ¬ G.Adj xc xa := hS.witnesses_not_adj hD h.rotate hzc hcb hca hza hab hac haa
  have nab : ¬ G.Adj xa xb := hS.witnesses_not_adj hD h.rotate.rotate hza hac hab hzb hbc hba hbb
  have eab : xa ≠ xb := fun e => haa (e ▸ hba)
  have eac : xa ≠ xc := fun e => haa (e ▸ hca)
  have ebc : xb ≠ xc := fun e => hbb (e ▸ hcb)
  -- the witnesses are the leaves of a second claw at `z`
  have h' : IsClaw G z xa xb xc :=
    ⟨hza, hzb, hzc, eab, eac, ebc, nab, fun t => nca t.symm, nbc⟩
  obtain ⟨K, hK, hz⟩ := hS.cover z
  have d1 := hS.leaf_double_of_centre h hK hz
  have d2 := hS.leaf_double_of_centre h.rotate hK hz
  have d3 := hS.leaf_double_of_centre h.rotate.rotate hK hz
  have e1 := hS.leaf_double_of_centre h' hK hz
  have e2 := hS.leaf_double_of_centre h'.rotate hK hz
  have e3 := hS.leaf_double_of_centre h'.rotate.rotate hK hz
  -- leaves and witnesses form the six-cycle `a, xb, c, xa, b, xc`
  have l1 : a ≠ xa := by rintro rfl; exact h.nab hab
  have l2 : b ≠ xb := by rintro rfl; exact h.nbc hbc
  have l3 : c ≠ xc := by rintro rfl; exact h.nac hca.symm
  refine hH K hK a xb c xa b xc ?_ ?_ hba.symm hbc hac.symm hab hcb.symm hca
    h.nac (fun t => haa t.symm) h.nab (fun t => nab t.symm) hbb nbc (fun t => h.nbc t.symm)
    (fun t => hcc t.symm) (fun t => nca t.symm)
  · intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [d1, e2, d3, e1, d2, e3]
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨hba.ne', h.ac, l1, h.ab, hca.ne'⟩, ⟨hbc.ne, eab.symm, l2.symm, ebc⟩,
      ⟨hac.ne', h.bc.symm, l3⟩, ⟨hab.ne, eac⟩, hcb.ne'⟩

end ExchangeFamily

end BK9

end
