import HighSeven.Foundations

/-! ## BK9.Interfaces -/

section
/-!
# Shared interface

Definitions and the basic consequences of minimality used by several later files.

Results that are still unproved here, or are quoted from the literature, are `Prop`s (`NoSix`,
`LowGallai`, `ClawFreeBK`, …).  A theorem that needs one takes it as an explicit hypothesis.  None
is ever an `axiom`.
-/

open Finset

namespace BK9

section General

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `G[D]` is connected (the empty set counts as connected). -/
def ConnOn (D : Finset V) : Prop :=
  ∀ u ∈ D, ∀ v ∈ D, Relation.ReflTransGen (fun a b => G.Adj a b ∧ b ∈ D) u v

/-- `G[D]` is connected and stays connected on deleting any one vertex. -/
def TwoConnOn (D : Finset V) : Prop := ConnOn G D ∧ ∀ v ∈ D, ConnOn G (D.erase v)

/-- `D` is a clique. -/
def CliqueOn (D : Finset V) : Prop := ∀ a ∈ D, ∀ b ∈ D, a ≠ b → G.Adj a b

/-- `G[D]` is a cycle of odd length (a triangle is allowed). -/
def OddCycleOn (D : Finset V) : Prop :=
  Odd D.card ∧ 3 ≤ D.card ∧ ConnOn G D ∧ ∀ v ∈ D, degIn G D v = 2

/-- `G[D]` is a Gallai forest: every two-connected induced subgraph is a clique or an odd
cycle. (Equivalently, every block is.) -/
def GallaiOn (D : Finset V) : Prop := ∀ B ⊆ D, TwoConnOn G B → CliqueOn G B ∨ OddCycleOn G B

/-- The vertices of degree exactly `k` in `G[H]`. -/
def lowPart (k : ℕ) (H : Finset V) : Finset V := H.filter fun v => degIn G H v = k

/-- **Gallai's low-vertex theorem**, as a statement about `G`. -/
def LowGallai (k : ℕ) : Prop := ∀ H, Crit G k H → GallaiOn G (lowPart G k H)

/-- Property (T): no triangle has six common neighbours. -/
def NoSix : Prop := ∀ a b c : V, G.Adj a b → G.Adj a c → G.Adj b c →
  ∀ S : Finset V, (∀ s ∈ S, G.Adj s a ∧ G.Adj s b ∧ G.Adj s c) → S.card ≤ 5

/-- `G[D]` is `d₁`-choosable: it can be coloured from any lists of size at least the degree in
`G[D]` minus one. -/
def D1On (D : Finset V) : Prop :=
  ∀ L : V → Finset ℕ, (∀ v ∈ D, degIn G D v ≤ (L v).card + 1) → ListCol G D L

end General

/-- Borodin–Kostochka at `Δ = 9` for claw-free graphs (Cranston–Rabern, arXiv 1206.1269,
Theorem 5.5).  Quoted; not proved here. -/
def ClawFreeBK : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v ≤ 9) → G.CliqueFree 9 → (∀ z a b c, ¬ IsClaw G z a b c) → G.Colorable 8

/-! ### Degrees and colourings of induced subgraphs -/

section Induce

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] in
theorem degree_induce_eq_degIn (R : Finset V) (v : (↑R : Set V)) [Fintype (↑R : Set V)]
    [DecidableRel (G.induce (↑R : Set V)).Adj] :
    (G.induce (↑R : Set V)).degree v = degIn G R v.1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, degIn,
    ← card_map (Function.Embedding.subtype _)]
  congr 1
  ext u
  simp only [mem_map, SimpleGraph.mem_neighborFinset, SimpleGraph.comap_adj,
    Function.Embedding.subtype_apply, mem_anchors, Subtype.exists, mem_coe]
  constructor
  · rintro ⟨x, hx, hadj, rfl⟩; exact ⟨hx, hadj⟩
  · rintro ⟨hx, hadj⟩; exact ⟨u, hx, hadj, rfl⟩

end Induce

/-! ### What minimality gives -/

section Minimality

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Minimality, general form.**  Let `G'` be any graph on the same vertex type (for example `G`
with some edges added or removed) and `R` a proper subset of the vertices.  If `G'[R]` has maximum
degree at most 9 and no 9-clique, it is 8-colourable. -/
theorem Mule.colOn_of_lt (hG : Mule G) (G' : SimpleGraph V) [DecidableRel G'.Adj] {R : Finset V}
    (hR : R ≠ univ) (hdeg : ∀ v ∈ R, degIn G' R v ≤ 9) (hK : ∀ K ⊆ R, ¬ G'.IsNClique 9 K) :
    ColOn G' R 8 := by
  classical
  rw [colOn_iff]
  by_contra hno
  have hC : Counterexample (G'.induce (↑R : Set V)) := by
    refine ⟨fun v => ?_, ?_, hno⟩
    · rw [degree_induce_eq_degIn]; exact hdeg v.1 v.2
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
  have h1 := hG.fewest _ (G'.induce (↑R : Set V)) hC
  have h2 : Fintype.card (↑R : Set V) = R.card := by simp
  have h3 : R.card < Fintype.card V := by
    rw [← card_univ]; exact card_lt_card (Finset.ssubset_univ_iff.mpr hR)
  omega

/-- Every proper induced subgraph of a mule is 8-colourable. -/
theorem Mule.colOn (hG : Mule G) {R : Finset V} (hR : R ≠ univ) : ColOn G R 8 :=
  hG.colOn_of_lt G hR (fun v _ => (degIn_le_degree R v).trans (hG.degree_le v))
    (fun K _ => hG.cliqueFree K)

/-- A mule is vertex-critical. -/
theorem Mule.crit (hG : Mule G) : Crit G 8 univ := by
  refine ⟨fun h => hG.not_colorable ((colOn_univ_iff G 8).mp h), fun v _ => hG.colOn ?_⟩
  intro h
  exact notMem_erase v univ (by rw [h]; exact mem_univ v)

/-- Degrees in a mule are 8 or 9. -/
theorem Mule.le_degree (hG : Mule G) (v : V) : 8 ≤ G.degree v := by
  rw [← degIn_univ]; exact hG.crit.le_degIn (mem_univ v)

/-- **The bridge lemma.** No nonempty induced subgraph of a mule is `d₁`-choosable. -/
theorem Mule.not_d1On (hG : Mule G) {D : Finset V} (hD : D.Nonempty) : ¬ D1On G D := by
  intro h
  refine hG.crit.no_choosable (subset_univ D) hD fun L hL => h L fun v hv => ?_
  have h1 := hL v hv
  have h2 := degIn_union (G := G) (disjoint_sdiff (s := D) (t := univ)) v
  rw [union_sdiff_of_subset (subset_univ D), degIn_univ] at h2
  have := hG.degree_le v
  omega

/-- A mule is connected. -/
theorem Mule.exists_crossing (hG : Mule G) {S : Finset V} (h1 : S.Nonempty) (h2 : S ≠ univ) :
    ∃ u ∈ S, ∃ v ∉ S, G.Adj u v := by
  by_contra hno
  push Not at hno
  obtain ⟨c, hc1, hc2⟩ := hG.colOn h2
  obtain ⟨d, hd1, hd2⟩ := hG.colOn (R := univ \ S) (by
    intro h
    obtain ⟨x, hx⟩ := h1
    have : x ∈ univ \ S := by rw [h]; exact mem_univ x
    exact (mem_sdiff.mp this).2 hx)
  refine hG.crit.1 ⟨fun v => if v ∈ S then c v else d v, ?_, ?_⟩
  · intro v _
    by_cases h : v ∈ S
    · simp only [h, ite_true]; exact hc1 v h
    · simp only [h, ite_false]; exact hd1 v (mem_sdiff.mpr ⟨mem_univ v, h⟩)
  · intro u _ v _ huv
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp only [hu, hv, ite_true, ite_false]
    · exact hc2 u hu v hv huv
    · exact absurd huv (hno u hu v hv)
    · exact absurd huv.symm (hno v hv u hu)
    · exact hd2 u (mem_sdiff.mpr ⟨mem_univ u, hu⟩) v (mem_sdiff.mpr ⟨mem_univ v, hv⟩) huv

end Minimality

end BK9

end

/-! ## BK9.GallaiForest -/

section
/-!
# Gallai's low-vertex theorem, the degree-list theorem, and Brooks' theorem

Everything here is proved; nothing is quoted.

* `listCol_of_surplus`: a connected set is colourable from lists of size at least the degree, if one
  vertex has a longer list.
* `brooks_set`: Brooks' theorem for a connected set (degrees at most `d`, all lists equal to one set
  of `d` colours), for every `d`.  The proof extends an induced path on three vertices to a longest
  path; no block structure is used.
* `listCol_of_twoConn`, `listCol_of_not_gallai`: the degree-list theorem (Borodin;
  Erdős–Rubin–Taylor).
* `lowGallai`: Gallai's theorem `LowGallai G k`, unconditionally.
* `Crit.clique_of_degIn_le`, `Crit.exists_high`, `colorable_of_brooks`: Brooks for critical sets and
  for graphs.
* `GallaiOn.even_cycle`, `GallaiOn.no_diamond`, `exists_endBlock`, `exists_two_endBlocks`:
  consequences for Gallai forests.
-/

open Finset Relation

namespace BK9

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace GallaiForest

/-! ### Reachability inside a set -/

/-- `v` can be reached from `u` by steps that end in `D`. -/
abbrev Reach (G : SimpleGraph V) (D : Finset V) (u v : V) : Prop :=
  ReflTransGen (fun a b => G.Adj a b ∧ b ∈ D) u v

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem Reach.mem {D : Finset V} {u v : V} (h : Reach G D u v) (hu : u ∈ D) : v ∈ D := by
  induction h with
  | refl => exact hu
  | tail _ h _ => exact h.2

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem Reach.symm {D : Finset V} {u v : V} (h : Reach G D u v) (hu : u ∈ D) :
    Reach G D v u := by
  induction h with
  | refl => exact .refl
  | tail h1 h2 ih => exact .head ⟨h2.1.symm, Reach.mem h1 hu⟩ ih

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem Reach.mono {D E : Finset V} {u v : V} (h : Reach G D u v) (hs : D ⊆ E) :
    Reach G E u v :=
  ReflTransGen.mono (fun _ _ h => ⟨h.1, hs h.2⟩) _ _ h

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem connOn_of_root {D : Finset V} {r : V} (hr : r ∈ D) (h : ∀ v ∈ D, Reach G D r v) :
    ConnOn G D :=
  fun u hu v hv => (Reach.symm (h u hu) hr).trans (h v hv)

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem reach_path {D : Finset V} {p : ℕ → V} {a b : ℕ} (hab : a ≤ b)
    (hp : ∀ i, a ≤ i → i < b → G.Adj (p i) (p (i + 1))) (hD : ∀ i, a ≤ i → i ≤ b → p i ∈ D) :
    Reach G D (p a) (p b) := by
  induction b, hab using Nat.le_induction with
  | base => exact .refl
  | succ n hn ih =>
    exact .tail (ih (fun i h1 h2 => hp i h1 (by omega)) (fun i h1 h2 => hD i h1 (by omega)))
      ⟨hp n hn (by omega), hD (n + 1) (by omega) le_rfl⟩

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- A connected set that is not a clique contains an induced path `y x z`. -/
theorem exists_induced_path {D : Finset V} (hc : ConnOn G D) (hn : ¬ CliqueOn G D) :
    ∃ x ∈ D, ∃ y ∈ D, ∃ z ∈ D, G.Adj x y ∧ G.Adj x z ∧ y ≠ z ∧ ¬ G.Adj y z := by
  by_contra hno
  push Not at hno
  refine hn fun a ha b hb hab => ?_
  have key : ∀ v, Reach G D a v → a = v ∨ G.Adj a v := by
    intro v h
    induction h with
    | refl => exact Or.inl rfl
    | @tail u w h1 h2 ih =>
      have hu := Reach.mem h1 ha
      rcases ih with rfl | ih
      · exact Or.inr h2.1
      · by_cases haw : a = w
        · exact Or.inl haw
        · exact Or.inr (hno u hu a ha w h2.2 ih.symm h2.1 haw)
  exact (key b (hc a ha b hb)).resolve_left hab

/-! ### Degrees after deleting vertices -/

theorem degIn_erase_lt {D : Finset V} {s v : V} (hs : s ∈ D) (h : G.Adj v s) :
    degIn G (D.erase s) v + 1 ≤ degIn G D v := by
  have h1 : insert s (anchors G (D.erase s) v) ⊆ anchors G D v := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_anchors.mpr ⟨hs, h⟩
    · have := mem_anchors.mp hx
      exact mem_anchors.mpr ⟨(mem_erase.mp this.1).2, this.2⟩
  have h2 := card_le_card h1
  rwa [card_insert_of_notMem (fun hx => notMem_erase s D (mem_anchors.mp hx).1)] at h2

theorem degIn_le_erase (D : Finset V) (s v : V) :
    degIn G D v ≤ degIn G (D.erase s) v + 1 := by
  unfold degIn anchors
  rw [filter_erase]
  have := pred_card_le_card_erase (s := D.filter (G.Adj v)) (a := s)
  omega

/-! ### Extending a list colouring -/

/-- The lists left on `E` by a colouring `c` of `D \ E`. -/
def left (G : SimpleGraph V) [DecidableRel G.Adj] (D E : Finset V) (L : V → Finset ℕ) (c : V → ℕ)
    (v : V) : Finset ℕ := L v \ (anchors G (D \ E) v).image c

theorem card_left {D E : Finset V} (hE : E ⊆ D) {L : V → Finset ℕ} (c : V → ℕ) {v : V}
    (h : degIn G D v ≤ (L v).card) : degIn G E v ≤ (left G D E L c v).card := by
  have h1 : (L v).card - ((anchors G (D \ E) v).image c).card ≤ (left G D E L c v).card :=
    le_card_sdiff _ _
  have h2 : ((anchors G (D \ E) v).image c).card ≤ degIn G (D \ E) v := card_image_le
  have h3 := degIn_union (G := G) (disjoint_sdiff (s := E) (t := D)) v
  rw [union_sdiff_of_subset hE] at h3
  omega

theorem glue {D E : Finset V} {L : V → Finset ℕ} {c : V → ℕ}
    (hc1 : ∀ v ∈ D \ E, c v ∈ L v) (hc2 : ∀ u ∈ D \ E, ∀ v ∈ D \ E, G.Adj u v → c u ≠ c v)
    (h : ListCol G E (left G D E L c)) : ListCol G D L := by
  obtain ⟨d, hd1, hd2⟩ := h
  have cross : ∀ u ∈ E, ∀ v ∈ D, v ∉ E → G.Adj u v → d u ≠ c v := by
    intro u hu v hv hvE huv heq
    exact (mem_sdiff.mp (hd1 u hu)).2 (mem_image.mpr
      ⟨v, mem_anchors.mpr ⟨mem_sdiff.mpr ⟨hv, hvE⟩, huv⟩, heq.symm⟩)
  refine ⟨fun v => if v ∈ E then d v else c v, ?_, ?_⟩
  · intro v hv
    by_cases h : v ∈ E
    · simp only [h, ite_true]
      exact (mem_sdiff.mp (hd1 v h)).1
    · simp only [h, ite_false]
      exact hc1 v (mem_sdiff.mpr ⟨hv, h⟩)
  · intro u hu v hv huv
    by_cases h1 : u ∈ E <;> by_cases h2 : v ∈ E <;> simp only [h1, h2, ite_true, ite_false]
    · exact hd2 u h1 v h2 huv
    · exact cross u h1 v hv h2 huv
    · exact (cross v h2 u hu h1 huv.symm).symm
    · exact hc2 u (mem_sdiff.mpr ⟨hu, h1⟩) v (mem_sdiff.mpr ⟨hv, h2⟩) huv

/-- Greedy colouring towards vertices with a surplus. -/
theorem listCol_of_reach_surplus (D : Finset V) (L : V → Finset ℕ)
    (hL : ∀ v ∈ D, degIn G D v ≤ (L v).card)
    (hs : ∀ v ∈ D, ∃ s ∈ D, degIn G D s < (L s).card ∧ Reach G D v s) : ListCol G D L := by
  induction D using Finset.strongInduction with
  | H D ih =>
    rcases D.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
    · exact ⟨fun _ => 0, by simp, by simp⟩
    obtain ⟨s, hsD, hslt, -⟩ := hs v₀ hv₀
    have hE : D.erase s = D \ {s} := (sdiff_singleton_eq_erase s D).symm
    obtain ⟨c, hc1, hc2⟩ : ListCol G (D.erase s) L := by
      refine ih _ (erase_ssubset hsD)
        (fun v hv => (degIn_mono (erase_subset _ _) v).trans (hL v (mem_erase.mp hv).2)) ?_
      intro v hv
      obtain ⟨t, htD, htlt, hr⟩ := hs v (mem_erase.mp hv).2
      have hvD := (mem_erase.mp hv).2
      have hvs := (mem_erase.mp hv).1
      clear hv
      induction hr using ReflTransGen.head_induction_on with
      | refl =>
        exact ⟨t, mem_erase.mpr ⟨hvs, htD⟩,
          lt_of_le_of_lt (degIn_mono (erase_subset _ _) t) htlt, .refl⟩
      | @head v w h1 h2 ih2 =>
        by_cases hws : w = s
        · refine ⟨v, mem_erase.mpr ⟨hvs, hvD⟩, ?_, .refl⟩
          have := degIn_erase_lt hsD (hws ▸ h1.1)
          have := hL v hvD
          omega
        · obtain ⟨t', h3, h4, h5⟩ := ih2 h1.2 hws
          exact ⟨t', h3, h4, .head ⟨h1.1, mem_erase.mpr ⟨hws, h1.2⟩⟩ h5⟩
    rw [hE] at hc1 hc2
    refine glue hc1 hc2 ?_
    have h1 : (L s).card - ((anchors G (D \ {s}) s).image c).card
        ≤ (left G D {s} L c s).card := le_card_sdiff _ _
    have h2 : ((anchors G (D \ {s}) s).image c).card ≤ degIn G (D \ {s}) s := card_image_le
    have h3 := degIn_mono (G := G) (sdiff_subset (s := D) (t := {s})) s
    obtain ⟨a, ha⟩ := card_pos.mp (show 0 < (left G D {s} L c s).card by omega)
    refine ⟨fun _ => a, fun u hu => by rw [mem_singleton.mp hu]; exact ha, ?_⟩
    intro u hu w hw huw
    rw [mem_singleton.mp hu, mem_singleton.mp hw] at huw
    exact absurd huw (G.loopless.irrefl s)

end GallaiForest

open GallaiForest

/-- **Surplus version of the degree-list theorem.**  A connected set is colourable from lists of
size at least the degree if some list is longer than the degree. -/
theorem listCol_of_surplus {D : Finset V} (hc : ConnOn G D) {L : V → Finset ℕ}
    (hL : ∀ v ∈ D, degIn G D v ≤ (L v).card) {s : V} (hs : s ∈ D)
    (hlt : degIn G D s < (L s).card) : ListCol G D L :=
  listCol_of_reach_surplus D L hL fun v hv => ⟨s, hs, hlt, hc v hv s hs⟩

namespace GallaiForest

/-- In a connected `D`, the complement of a nonempty `E` can be coloured from lists of size at
least the degree in `D`. -/
theorem listCol_sdiff {D E : Finset V} (hc : ConnOn G D) (hE : E ⊆ D) (hne : E.Nonempty)
    {L : V → Finset ℕ} (hL : ∀ v ∈ D, degIn G D v ≤ (L v).card) : ListCol G (D \ E) L := by
  obtain ⟨e, he⟩ := hne
  refine listCol_of_reach_surplus _ L
    (fun v hv => (degIn_mono sdiff_subset v).trans (hL v (mem_sdiff.mp hv).1)) ?_
  intro v hv
  obtain ⟨hvD, hvE⟩ := mem_sdiff.mp hv
  have hr : Reach G D v e := hc v hvD e (hE he)
  clear hv
  induction hr using ReflTransGen.head_induction_on with
  | refl => exact absurd he hvE
  | @head v w h1 h2 ih =>
    by_cases hw : w ∈ E
    · refine ⟨v, mem_sdiff.mpr ⟨hvD, hvE⟩, ?_, .refl⟩
      have h3 := degIn_erase_lt h1.2 h1.1
      have h4 := hL v hvD
      have h5 : degIn G (D \ E) v ≤ degIn G (D.erase w) v := degIn_mono (fun x hx =>
        mem_erase.mpr ⟨fun h => (mem_sdiff.mp hx).2 (h ▸ hw), (mem_sdiff.mp hx).1⟩) v
      omega
    · obtain ⟨s, h3, h4, h5⟩ := ih h1.2 hw
      exact ⟨s, h3, h4, .head ⟨h1.1, mem_sdiff.mpr ⟨h1.2, hw⟩⟩ h5⟩

/-- Colour `x` with a colour missing from the list of its neighbour `y`, then finish towards
`y`. -/
theorem listCol_of_diff {B : Finset V} {L : V → Finset ℕ}
    (hL : ∀ v ∈ B, degIn G B v ≤ (L v).card) {x y : V} (hx : x ∈ B) (hy : y ∈ B)
    (hxy : G.Adj x y) (hc : ConnOn G (B.erase x)) {a : ℕ} (ha : a ∈ L x) (ha' : a ∉ L y) :
    ListCol G B L := by
  have hsd : B \ B.erase x = {x} := by
    ext v; simp only [mem_sdiff, mem_erase, mem_singleton]; constructor
    · tauto
    · rintro rfl; tauto
  refine glue (E := B.erase x) (c := fun _ => a) ?_ ?_ ?_
  · intro v hv; rw [hsd] at hv; rw [mem_singleton.mp hv]; exact ha
  · intro u hu v hv huv
    rw [hsd] at hu hv
    rw [mem_singleton.mp hu, mem_singleton.mp hv] at huv
    exact absurd huv (G.loopless.irrefl x)
  · refine listCol_of_surplus hc
      (fun v hv => card_left (erase_subset _ _) _ (hL v (mem_erase.mp hv).2))
      (mem_erase.mpr ⟨hxy.ne', hy⟩) ?_
    have h1 : left G B (B.erase x) L (fun _ => a) y = L y := by
      unfold left
      rw [Finset.sdiff_eq_self_iff_disjoint, Finset.disjoint_left]
      intro b hb hb'
      obtain ⟨u, -, rfl⟩ := mem_image.mp hb'
      exact ha' hb
    rw [h1]
    have := degIn_erase_lt hx hxy.symm
    have := hL y hy
    omega

/-- In a two-connected set, lists of size at least the degree with no colouring are all
equal, and their size is the common degree. -/
theorem lists_equal {B : Finset V} (hB : TwoConnOn G B) (hne : B.Nonempty) {L : V → Finset ℕ}
    (hL : ∀ v ∈ B, degIn G B v ≤ (L v).card) (hno : ¬ ListCol G B L) :
    ∃ S : Finset ℕ, ∀ v ∈ B, L v = S ∧ degIn G B v = S.card := by
  obtain ⟨r, hr⟩ := hne
  have hsub : ∀ x ∈ B, ∀ y ∈ B, G.Adj x y → L x ⊆ L y := by
    intro x hx y hy hxy a ha
    by_contra ha'
    exact hno (listCol_of_diff hL hx hy hxy (hB.2 x hx) ha ha')
  have hall : ∀ v, Reach G B r v → L v = L r := by
    intro v h
    induction h with
    | refl => rfl
    | tail h1 h2 ih =>
      have := Reach.mem h1 hr
      rw [← ih]
      exact (hsub _ h2.2 _ this h2.1.symm).antisymm (hsub _ this _ h2.2 h2.1)
  refine ⟨L r, fun v hv => ?_⟩
  have h1 := hall v (hB.1 r hr v hv)
  refine ⟨h1, ?_⟩
  by_contra h
  have := hL v hv
  rw [← h1] at h
  exact hno (listCol_of_surplus hB.1 hL hv (by omega))

/-! ### Paths indexed by natural numbers -/

/-- `p 0, …, p r` is a path in `G[B]`. -/
structure PathIn (G : SimpleGraph V) (B : Finset V) (p : ℕ → V) (r : ℕ) : Prop where
  mem : ∀ i ≤ r, p i ∈ B
  adj : ∀ i < r, G.Adj (p i) (p (i + 1))
  inj : ∀ i ≤ r, ∀ j ≤ r, p i = p j → i = j

/-- The vertices `p j, …, p r`. -/
def seg (p : ℕ → V) (j r : ℕ) : Finset V := (Icc j r).image p

theorem mem_seg {p : ℕ → V} {j r : ℕ} {v : V} : v ∈ seg p j r ↔ ∃ i, j ≤ i ∧ i ≤ r ∧ p i = v := by
  simp [seg, and_assoc]

omit [DecidableRel G.Adj] in
theorem PathIn.seg_subset {B : Finset V} {p : ℕ → V} {r : ℕ} (hp : PathIn G B p r) (j : ℕ) :
    seg p j r ⊆ B := by
  intro v hv
  obtain ⟨i, -, h, rfl⟩ := mem_seg.mp hv
  exact hp.mem i h

omit [DecidableRel G.Adj] in
/-- If `p r` is adjacent to `p j`, then `p j, …, p r` is a cycle, and stays connected on deleting
any one vertex. -/
theorem PathIn.conn_erase {B : Finset V} {p : ℕ → V} {r j m : ℕ} (hp : PathIn G B p r)
    (hadj : G.Adj (p r) (p j)) (hjm : j ≤ m) (hmr : m ≤ r) :
    ConnOn G ((seg p j r).erase (p m)) := by
  have hmem : ∀ i, j ≤ i → i ≤ r → i ≠ m → p i ∈ (seg p j r).erase (p m) := fun i h1 h2 h3 =>
    mem_erase.mpr ⟨fun h => h3 (hp.inj i h2 m hmr h), mem_seg.mpr ⟨i, h1, h2, rfl⟩⟩
  have hex : ∀ v ∈ (seg p j r).erase (p m), ∃ i, j ≤ i ∧ i ≤ r ∧ i ≠ m ∧ p i = v := by
    intro v hv
    obtain ⟨h1, h2⟩ := mem_erase.mp hv
    obtain ⟨i, h3, h4, rfl⟩ := mem_seg.mp h2
    exact ⟨i, h3, h4, fun h => h1 (by rw [h]), rfl⟩
  have up : ∀ i, j ≤ i → i < m → Reach G ((seg p j r).erase (p m)) (p j) (p i) := fun i h1 h2 =>
    reach_path h1 (fun k _ h4 => hp.adj k (by omega))
      (fun k h3 h4 => hmem k h3 (by omega) (by omega))
  rcases Nat.lt_or_ge m r with hlt | hge
  · have hr := hmem r (by omega) le_rfl (by omega)
    refine connOn_of_root hr fun v hv => ?_
    obtain ⟨i, h1, h2, h3, rfl⟩ := hex v hv
    rcases Nat.lt_or_ge i m with h | h
    · exact .head ⟨hadj, hmem j le_rfl (by omega) (by omega)⟩ (up i h1 h)
    · exact Reach.symm (reach_path h2 (fun k _ h4 => hp.adj k h4)
        (fun k h3 h4 => hmem k (by omega) h4 (by omega))) hv
  · obtain rfl : m = r := by omega
    by_cases hj : j = m
    · subst hj; exact absurd hadj (G.loopless.irrefl _)
    · refine connOn_of_root (hmem j le_rfl hjm hj) fun v hv => ?_
      obtain ⟨i, h1, h2, h3, rfl⟩ := hex v hv
      exact up i h1 (by omega)

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- An edge leaving a nonempty proper subset of a connected set. -/
theorem exists_crossing {B C : Finset V} (hc : ConnOn G B) (hC : C ⊆ B) (hne : C.Nonempty)
    {b : V} (hb : b ∈ B) (hb' : b ∉ C) : ∃ u ∈ C, ∃ v ∈ B, v ∉ C ∧ G.Adj u v := by
  obtain ⟨a, ha⟩ := hne
  by_contra hno
  push Not at hno
  have : ∀ v, Reach G B a v → v ∈ C := by
    intro v h
    induction h with
    | refl => exact ha
    | tail h1 h2 ih =>
      by_contra h3
      exact hno _ ih _ h2.2 h3 h2.1
  exact hb' (this b (hc a (hC ha) b hb))

theorem three_le_degIn {B : Finset V} {v a b c : V} (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (h1 : G.Adj v a) (h2 : G.Adj v b)
    (h3 : G.Adj v c) : 3 ≤ degIn G B v := by
  have h : ({a, b, c} : Finset V).card = 3 := card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩
  rw [← h]
  refine le_degIn_of_subset ?_ ?_
  · intro x; simp only [mem_insert, mem_singleton]; rintro (rfl | rfl | rfl) <;> assumption
  · intro x; simp only [mem_insert, mem_singleton]; rintro (rfl | rfl | rfl) <;> assumption

omit [DecidableRel G.Adj] in
/-- A longest path extending some induced path on three vertices. -/
theorem exists_longest {B : Finset V} (hc : ConnOn G B) (hK : ¬ CliqueOn G B) :
    ∃ p r, PathIn G B p r ∧ 2 ≤ r ∧ ¬ G.Adj (p 0) (p 2) ∧
      ∀ u ∈ B, G.Adj (p r) u → ∃ i ≤ r, p i = u := by
  classical
  let Q : ℕ → Prop := fun r => ∃ p, PathIn G B p r ∧ 2 ≤ r ∧ ¬ G.Adj (p 0) (p 2)
  have hbound : ∀ r, Q r → r ≤ B.card := by
    rintro r ⟨p, hp, -⟩
    have h1 : (seg p 0 r).card = r + 1 := by
      rw [seg, card_image_of_injOn, Nat.card_Icc]; · omega
      intro i hi j hj hij
      exact hp.inj i (mem_Icc.mp (mem_coe.mp hi)).2 j (mem_Icc.mp (mem_coe.mp hj)).2 hij
    have h2 := card_le_card (hp.seg_subset 0)
    omega
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz, hn⟩ := exists_induced_path hc hK
  have h2 : Q 2 := by
    refine ⟨fun i => if i = 0 then y else if i = 1 then x else z, ⟨?_, ?_, ?_⟩, le_rfl, by simpa⟩
    · intro i _; split_ifs <;> assumption
    · intro i hi
      interval_cases i
      · simpa using hxy.symm
      · simpa using hxz
    · intro i hi j hj
      interval_cases i <;> interval_cases j <;>
        simp [hxy.ne, hxy.ne', hxz.ne, hxz.ne', hyz, hyz.symm]
  have hspec := Nat.findGreatest_spec (P := Q) (hbound 2 h2) h2
  have hmax : ∀ m, Q m → m ≤ Nat.findGreatest Q B.card := fun m hm =>
    Nat.le_findGreatest (hbound m hm) hm
  revert hspec hmax
  generalize Nat.findGreatest Q B.card = r
  rintro ⟨p, hp, hr, hnadj⟩ hmax
  refine ⟨p, r, hp, hr, hnadj, fun u hu hadj => ?_⟩
  by_contra hno
  push Not at hno
  have hlt : ∀ i ≤ r, Function.update p (r + 1) u i = p i := fun i hi =>
    Function.update_of_ne (by omega) _ _
  have heq : Function.update p (r + 1) u (r + 1) = u := Function.update_self _ _ _
  have : Q (r + 1) := by
    refine ⟨Function.update p (r + 1) u, ⟨?_, ?_, ?_⟩, by omega, ?_⟩
    · intro i hi
      rcases Nat.lt_or_ge r i with h | h
      · obtain rfl : i = r + 1 := by omega
        rw [heq]; exact hu
      · rw [hlt i h]; exact hp.mem i h
    · intro i hi
      rcases Nat.lt_or_ge i r with h | h
      · rw [hlt i (by omega), hlt (i + 1) (by omega)]; exact hp.adj i h
      · obtain rfl : i = r := by omega
        rw [hlt i le_rfl, heq]; exact hadj
    · intro i hi j hj hij
      rcases Nat.lt_or_ge r i with h | h <;> rcases Nat.lt_or_ge r j with h' | h'
      · omega
      · obtain rfl : i = r + 1 := by omega
        rw [heq, hlt j h'] at hij
        exact absurd hij.symm (hno j h')
      · obtain rfl : j = r + 1 := by omega
        rw [heq, hlt i h] at hij
        exact absurd hij (hno i h)
      · rw [hlt i h, hlt j h'] at hij
        exact hp.inj i h j h' hij
    · rw [hlt 0 (by omega), hlt 2 hr]; exact hnadj
  have := hmax _ this
  omega

/-- The path covers `B`, and there are at least three colours. -/
theorem brooks_cover {B S : Finset _} {p : ℕ → V} {r : ℕ} (hp : PathIn G B p r) (hr : 2 ≤ r)
    (hn : ¬ G.Adj (p 0) (p 2)) (hcov : ∀ u ∈ B, ∃ i ≤ r, p i = u)
    (hd : ∀ v ∈ B, degIn G B v = S.card) (hS : 3 ≤ S.card) :
    ListCol G B (fun _ => S) := by
  have m0 := hp.mem 0 (by omega)
  have m1 := hp.mem 1 (by omega)
  have m2 := hp.mem 2 (by omega)
  have a01 : G.Adj (p 0) (p 1) := hp.adj 0 (by omega)
  have a12 : G.Adj (p 1) (p 2) := hp.adj 1 (by omega)
  have n02 : p 2 ≠ p 0 := fun h => by have := hp.inj 2 hr 0 (by omega) h; omega
  have hE : (B.erase (p 0)).erase (p 2) ⊆ B := (erase_subset _ _).trans (erase_subset _ _)
  have d1 := degIn_erase_lt m0 a01.symm
  have d2 := degIn_erase_lt (D := B.erase (p 0)) (mem_erase.mpr ⟨n02, m2⟩) a12
  have d3 := hd _ m1
  have hmem : ∀ i ≤ r, i ≠ 0 → i ≠ 2 → p i ∈ (B.erase (p 0)).erase (p 2) := fun i h h0 h2 =>
    mem_erase.mpr ⟨fun e => h2 (hp.inj i h 2 hr e), mem_erase.mpr
      ⟨fun e => h0 (hp.inj i h 0 (by omega) e), hp.mem i h⟩⟩
  have d4 := degIn_le_erase (G := G) B (p 0) (p 1)
  have d5 := degIn_le_erase (G := G) (B.erase (p 0)) (p 2) (p 1)
  -- a third neighbour `p m` of `p 1`
  obtain ⟨w, hw, hwadj⟩ := degIn_pos_iff.mp
    (show 0 < degIn G ((B.erase (p 0)).erase (p 2)) (p 1) by omega)
  obtain ⟨m, hm, rfl⟩ := hcov w (hE hw)
  have hm0 : m ≠ 0 := fun h => (mem_erase.mp (mem_erase.mp hw).2).1 (by rw [h])
  have hm1 : m ≠ 1 := fun h => G.loopless.irrefl (p 1) (by rw [h] at hwadj; exact hwadj)
  have hm2 : m ≠ 2 := fun h => (mem_erase.mp hw).1 (by rw [h])
  have hconn : ConnOn G ((B.erase (p 0)).erase (p 2)) := by
    refine connOn_of_root hw fun v hv => ?_
    obtain ⟨i, hi, rfl⟩ := hcov v (hE hv)
    have hi0 : i ≠ 0 := fun h => (mem_erase.mp (mem_erase.mp hv).2).1 (by rw [h])
    have hi2 : i ≠ 2 := fun h => (mem_erase.mp hv).1 (by rw [h])
    by_cases hi1 : i = 1
    · subst hi1; exact .single ⟨hwadj.symm, hv⟩
    · rcases le_total m i with h | h
      · exact reach_path h (fun k _ h2 => hp.adj k (by omega))
          (fun k h1 h2 => hmem k (by omega) (by omega) (by omega))
      · exact Reach.symm (reach_path h (fun k _ h2 => hp.adj k (by omega))
          (fun k h1 h2 => hmem k (by omega) (by omega) (by omega))) hv
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < S.card by omega)
  have hsd : ∀ v ∈ B \ (B.erase (p 0)).erase (p 2), v = p 0 ∨ v = p 2 := by
    intro v hv
    simp only [mem_sdiff, mem_erase] at hv
    tauto
  refine glue (E := (B.erase (p 0)).erase (p 2)) (c := fun _ => a) (fun _ _ => ha) ?_ ?_
  · intro u hu v hv huv
    rcases hsd u hu with rfl | rfl <;> rcases hsd v hv with rfl | rfl
    · exact absurd huv (G.loopless.irrefl _)
    · exact absurd huv hn
    · exact absurd huv.symm hn
    · exact absurd huv (G.loopless.irrefl _)
  · refine listCol_of_surplus hconn
      (fun v hv => card_left hE _ (hd v (hE hv)).le) (hmem 1 (by omega) (by omega) (by omega)) ?_
    have h1 : S.erase a ⊆ left G B ((B.erase (p 0)).erase (p 2)) (fun _ => S) (fun _ => a) (p 1) := by
      intro b hb
      refine mem_sdiff.mpr ⟨(mem_erase.mp hb).2, fun h => ?_⟩
      obtain ⟨u, -, rfl⟩ := mem_image.mp h
      exact (mem_erase.mp hb).1 rfl
    have h2 := card_le_card h1
    rw [card_erase_of_mem ha] at h2
    omega

/-- The path covers `B`, and there are at most two colours. -/
theorem brooks_cover_two {B S : Finset _} {p : ℕ → V} {r : ℕ} (hc : ConnOn G B)
    (hp : PathIn G B p r) (hr : 2 ≤ r)
    (hcov : ∀ u ∈ B, ∃ i ≤ r, p i = u)
    (hd : ∀ v ∈ B, degIn G B v = S.card) (hS : S.card ≤ 2) (hO : ¬ OddCycleOn G B) :
    ListCol G B (fun _ => S) := by
  have ne : ∀ i ≤ r, ∀ j ≤ r, i ≠ j → p i ≠ p j := fun i hi j hj h e => h (hp.inj i hi j hj e)
  have hdeg : ∀ i ≤ r, degIn G B (p i) ≤ 2 := fun i hi => by rw [hd _ (hp.mem i hi)]; exact hS
  have h2 : S.card = 2 := by
    refine hS.antisymm ?_
    rw [← hd _ (hp.mem 1 (by omega)), ← card_pair (ne 0 (by omega) 2 hr (by omega))]
    refine le_degIn_of_subset ?_ ?_
    · intro x; simp only [mem_insert, mem_singleton]
      rintro (rfl | rfl)
      · exact hp.mem 0 (by omega)
      · exact hp.mem 2 hr
    · intro x; simp only [mem_insert, mem_singleton]
      rintro (rfl | rfl)
      · exact (hp.adj 0 (by omega)).symm
      · exact hp.adj 1 (by omega)
  have hcard : B.card = r + 1 := by
    have : B = (Icc 0 r).image p := by
      ext v
      constructor
      · intro hv
        obtain ⟨i, hi, rfl⟩ := hcov v hv
        exact mem_image_of_mem _ (mem_Icc.mpr ⟨Nat.zero_le _, hi⟩)
      · intro hv
        exact hp.seg_subset 0 hv
    rw [this, card_image_of_injOn, Nat.card_Icc]; · omega
    intro i hi j hj hij
    exact hp.inj i (mem_Icc.mp (mem_coe.mp hi)).2 j (mem_Icc.mp (mem_coe.mp hj)).2 hij
  have hodd : Odd r := by
    by_contra h
    rw [Nat.not_odd_iff_even] at h
    exact hO ⟨by rw [hcard]; exact h.add_one, by omega, hc, fun v hv => (hd v hv).trans h2⟩
  have hadj : ∀ i k, i < k → k ≤ r → G.Adj (p i) (p k) → k = i + 1 ∨ (i = 0 ∧ k = r) := by
    intro i k hik hk hadj
    by_contra hno
    push Not at hno
    by_cases hi : i = 0
    · have hkr : k ≠ r := hno.2 hi
      subst hi
      have := three_le_degIn (hp.mem (k - 1) (by omega)) (hp.mem (k + 1) (by omega))
        (hp.mem 0 (by omega)) (ne _ (by omega) _ (by omega) (by omega))
        (ne _ (by omega) _ (by omega) (by omega)) (ne _ (by omega) _ (by omega) (by omega))
        (v := p k) (G := G) (by
          have := hp.adj (k - 1) (by omega)
          rw [show k - 1 + 1 = k by omega] at this
          exact this.symm) (hp.adj k (by omega)) hadj.symm
      have := hdeg k hk
      omega
    · have := three_le_degIn (hp.mem (i - 1) (by omega)) (hp.mem (i + 1) (by omega))
        (hp.mem k hk) (ne _ (by omega) _ (by omega) (by omega))
        (ne _ (by omega) _ (by omega) (by omega)) (ne _ (by omega) _ (by omega) (by omega))
        (v := p i) (G := G) (by
          have := hp.adj (i - 1) (by omega)
          rw [show i - 1 + 1 = i by omega] at this
          exact this.symm) (hp.adj i (by omega)) hadj
      have := hdeg i (by omega)
      omega
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp h2
  classical
  have hcol : ∃ c : V → ℕ, ∀ i ≤ r, c (p i) = if Even i then a else b := by
    refine ⟨fun v => if ∃ i ≤ r, Even i ∧ p i = v then a else b, fun i hi => ?_⟩
    by_cases h : Even i
    · simp only [h, ite_true]
      exact ite_eq_left ⟨i, hi, h, rfl⟩
    · simp only [h]
      refine ite_eq_right ?_
      rintro ⟨j, hj, hj', e⟩
      exact h (hp.inj j hj i hi e ▸ hj')
  obtain ⟨c, hc⟩ := hcol
  have key : ∀ i k, i < k → k ≤ r → G.Adj (p i) (p k) → c (p i) ≠ c (p k) := by
    intro i k hik hk h
    rw [hc i (by omega), hc k hk]
    rcases hadj i k hik hk h with rfl | ⟨rfl, rfl⟩
    · by_cases h : Even i
      · simp [h, Nat.even_add_one, hab]
      · simp [h, Nat.even_add_one, hab.symm]
    · simp [Nat.not_even_iff_odd.mpr hodd, hab]
  refine ⟨c, ?_, ?_⟩
  · intro v hv
    obtain ⟨i, hi, rfl⟩ := hcov v hv
    rw [hc i hi]
    split_ifs <;> simp
  · intro u hu v hv huv
    obtain ⟨i, hi, rfl⟩ := hcov u hu
    obtain ⟨k, hk, rfl⟩ := hcov v hv
    rcases Nat.lt_trichotomy i k with h | h | h
    · exact key i k h hk huv
    · subst h; exact absurd huv (G.loopless.irrefl _)
    · exact (key k i h hi huv.symm).symm

/-- The path misses a vertex of `B`. -/
theorem brooks_miss {B S : Finset _} {p : ℕ → V} {r : ℕ} (hc : ConnOn G B)
    (hp : PathIn G B p r) (hr : 2 ≤ r) (hend : ∀ u ∈ B, G.Adj (p r) u → ∃ i ≤ r, p i = u)
    {b : V} (hb : b ∈ B) (hb' : ∀ i ≤ r, p i ≠ b)
    (hd : ∀ v ∈ B, degIn G B v ≤ S.card) : ListCol G B (fun _ => S) := by
  classical
  have hex : ∃ j, j < r ∧ G.Adj (p r) (p j) := by
    have := hp.adj (r - 1) (by omega)
    rw [show r - 1 + 1 = r by omega] at this
    exact ⟨r - 1, by omega, this.symm⟩
  obtain ⟨hjr, hjadj⟩ := Nat.find_spec hex
  have hjmin : ∀ i, i < r → G.Adj (p r) (p i) → Nat.find hex ≤ i := fun i h1 h2 =>
    Nat.find_min' hex ⟨h1, h2⟩
  revert hjr hjadj hjmin
  generalize Nat.find hex = j
  intro hjr hjadj hjmin
  have hC := hp.seg_subset j
  have hCne : (seg p j r).Nonempty := ⟨p r, mem_seg.mpr ⟨r, hjr.le, le_rfl, rfl⟩⟩
  obtain ⟨u, hu, v, hv, hvC, huv⟩ := exists_crossing hc hC hCne hb (by
    intro h
    obtain ⟨i, -, h2, h3⟩ := mem_seg.mp h
    exact hb' i h2 h3)
  obtain ⟨i₀, hi₀, hi₀r, rfl⟩ := mem_seg.mp hu
  -- the last vertex of the cycle with a neighbour outside
  let Q : ℕ → Prop := fun i => j ≤ i ∧ ∃ v ∈ B, v ∉ seg p j r ∧ G.Adj (p i) v
  have hQ : Q i₀ := ⟨hi₀, v, hv, hvC, huv⟩
  have hspec := Nat.findGreatest_spec (P := Q) hi₀r hQ
  have hle : Nat.findGreatest Q r ≤ r := Nat.findGreatest_le r
  have hmax : ∀ i, Nat.findGreatest Q r < i → i ≤ r → ¬ Q i := fun i h1 h2 =>
    Nat.findGreatest_is_greatest h1 h2
  revert hspec hle hmax
  generalize Nat.findGreatest Q r = i
  rintro ⟨hji, w, hwB, hwC, hw⟩ hle hmax
  have hir : i < r := by
    refine lt_of_le_of_ne hle ?_
    rintro rfl
    obtain ⟨k, hk, rfl⟩ := hend w hwB hw
    have hk' : k ≠ i := by rintro rfl; exact G.loopless.irrefl _ hw
    exact hwC (mem_seg.mpr ⟨k, hjmin k (by omega) hw, hk, rfl⟩)
  obtain ⟨c, hc1, hc2⟩ := listCol_sdiff hc hC hCne hd
  refine glue hc1 hc2 ?_
  have hwBC : w ∈ B \ seg p j r := mem_sdiff.mpr ⟨hwB, hwC⟩
  refine listCol_of_diff (x := p (i + 1)) (y := p i) (a := c w)
    (fun v hv => card_left hC c (hd v (hC hv)))
    (mem_seg.mpr ⟨i + 1, by omega, by omega, rfl⟩) (mem_seg.mpr ⟨i, hji, hle, rfl⟩)
    (hp.adj i hir).symm (hp.conn_erase hjadj (by omega) (by omega)) ?_ ?_
  · refine mem_sdiff.mpr ⟨hc1 w hwBC, fun h => ?_⟩
    obtain ⟨t, ht, -⟩ := mem_image.mp h
    obtain ⟨ht1, ht2⟩ := mem_anchors.mp ht
    obtain ⟨ht3, ht4⟩ := mem_sdiff.mp ht1
    exact hmax (i + 1) (by omega) (by omega) ⟨by omega, t, ht3, ht4, ht2⟩
  · intro h
    exact (mem_sdiff.mp h).2 (mem_image_of_mem c (mem_anchors.mpr ⟨hwBC, hw⟩))

end GallaiForest

/-- **Brooks' theorem for a connected set.**  If `G[B]` is connected with all degrees at most
`|S|`, and is neither a clique nor an odd cycle, it can be coloured with the colours in `S`. -/
theorem brooks_set {B : Finset V} (hc : ConnOn G B) {S : Finset ℕ}
    (hd : ∀ v ∈ B, degIn G B v ≤ S.card) (hK : ¬ CliqueOn G B) (hO : ¬ OddCycleOn G B) :
    ListCol G B (fun _ => S) := by
  by_cases hs : ∃ s ∈ B, degIn G B s < S.card
  · obtain ⟨s, hs, hlt⟩ := hs
    exact listCol_of_surplus hc hd hs hlt
  push Not at hs
  have heq : ∀ v ∈ B, degIn G B v = S.card := fun v hv => (hd v hv).antisymm (hs v hv)
  obtain ⟨p, r, hp, hr, hn, hend⟩ := exists_longest hc hK
  by_cases hcov : ∀ u ∈ B, ∃ i ≤ r, p i = u
  · rcases Nat.lt_or_ge 2 S.card with h | h
    · exact brooks_cover hp hr hn hcov heq h
    · exact brooks_cover_two hc hp hr hcov heq h hO
  · push Not at hcov
    obtain ⟨b, hb, hb'⟩ := hcov
    exact brooks_miss hc hp hr hend hb hb' hd

/-- **Degree-list theorem, two-connected case.**  A two-connected set that is neither a clique nor
an odd cycle is colourable from all lists of size at least the degree. -/
theorem listCol_of_twoConn {B : Finset V} (hB : TwoConnOn G B) (hK : ¬ CliqueOn G B)
    (hO : ¬ OddCycleOn G B) {L : V → Finset ℕ} (hL : ∀ v ∈ B, degIn G B v ≤ (L v).card) :
    ListCol G B L := by
  by_contra hno
  have hne : B.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    subst h
    exact hK (by simp [CliqueOn])
  obtain ⟨S, hS⟩ := lists_equal hB hne hL hno
  obtain ⟨c, h1, h2⟩ := brooks_set hB.1 (S := S) (fun v hv => (hS v hv).2.le) hK hO
  exact hno ⟨c, fun v hv => by rw [(hS v hv).1]; exact h1 v hv, h2⟩

/-- **Degree-list theorem** (Borodin; Erdős–Rubin–Taylor).  A connected set that is not a Gallai
set is colourable from all lists of size at least the degree. -/
theorem listCol_of_not_gallai {D : Finset V} (hc : ConnOn G D) (hD : ¬ GallaiOn G D)
    {L : V → Finset ℕ} (hL : ∀ v ∈ D, degIn G D v ≤ (L v).card) : ListCol G D L := by
  unfold GallaiOn at hD
  push Not at hD
  obtain ⟨B, hBD, hB, hK, hO⟩ := hD
  have hne : B.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    subst h
    exact hK (by simp [CliqueOn])
  obtain ⟨c, hc1, hc2⟩ := listCol_sdiff hc hBD hne hL
  exact glue hc1 hc2 (listCol_of_twoConn hB hK hO fun v hv => card_left hBD c (hL v (hBD hv)))

/-- **Gallai's low-vertex theorem.**  In a `k`-critical set the vertices of degree `k` induce a
Gallai forest. -/
theorem lowGallai (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : LowGallai G k := by
  intro H hH B hB h2
  by_contra hno
  push Not at hno
  have hBH : B ⊆ H := hB.trans (filter_subset _ _)
  have hne : B.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    subst h
    exact hno.1 (by simp [CliqueOn])
  exact hH.no_choosable hBH hne fun L hL => listCol_of_twoConn h2 hno.1 hno.2 fun v hv =>
    low_list hBH (mem_filter.mp (hB hv)).2 (hL v hv) le_rfl

/-! ### Brooks' theorem for critical sets and for graphs -/

omit [DecidableRel G.Adj] in
/-- A critical set is connected. -/
theorem Crit.connOn {k : ℕ} {H : Finset V} (hH : Crit G k H) : ConnOn G H := by
  classical
  intro u hu v hv
  by_contra hno
  obtain ⟨c, hc1, hc2⟩ := hH.2 v hv
  obtain ⟨d, hd1, hd2⟩ := hH.2 u hu
  have e1 : ∀ x ∈ H, Reach G H u x → x ∈ H.erase v := fun x hx h =>
    mem_erase.mpr ⟨by rintro rfl; exact hno h, hx⟩
  have e2 : ∀ x ∈ H, ¬ Reach G H u x → x ∈ H.erase u := fun x hx h =>
    mem_erase.mpr ⟨by rintro rfl; exact h .refl, hx⟩
  refine hH.1 ⟨fun x => if Reach G H u x then c x else d x, ?_, ?_⟩
  · intro x hx
    by_cases h : Reach G H u x <;> simp only [h, ite_true, ite_false]
    · exact hc1 x (e1 x hx h)
    · exact hd1 x (e2 x hx h)
  · intro x hx y hy hxy
    by_cases h1 : Reach G H u x <;> by_cases h2 : Reach G H u y <;>
      simp only [h1, h2, ite_true, ite_false]
    · exact hc2 x (e1 x hx h1) y (e1 y hy h2) hxy
    · exact absurd (h1.tail ⟨hxy, hy⟩) h2
    · exact absurd (h2.tail ⟨hxy.symm, hx⟩) h1
    · exact hd2 x (e2 x hx h1) y (e2 y hy h2) hxy

omit [DecidableRel G.Adj] in
theorem Crit.nonempty {k : ℕ} {H : Finset V} (hH : Crit G k H) : H.Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty] at h
  subst h
  exact hH.1 ⟨fun _ => 0, by simp, by simp⟩

theorem CliqueOn.degIn_add_one {D : Finset V} (hD : CliqueOn G D) {v : V} (hv : v ∈ D) :
    degIn G D v + 1 = D.card := by
  have : anchors G D v = D.erase v := by
    ext u
    rw [mem_anchors, mem_erase]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2.ne', h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, hD v hv u h2 h1.symm⟩
  rw [degIn, this, card_erase_add_one hv]

/-- **Brooks' theorem for critical sets.**  If `k ≥ 3` and all degrees in a `k`-critical set are at
most `k`, the set is a clique on `k + 1` vertices. -/
theorem Crit.clique_of_degIn_le {k : ℕ} (hk : 3 ≤ k) {H : Finset V} (hH : Crit G k H)
    (hd : ∀ v ∈ H, degIn G H v ≤ k) : G.IsNClique (k + 1) H := by
  obtain ⟨v, hv⟩ := hH.nonempty
  have h1 := hH.le_degIn hv
  have hK : CliqueOn G H := by
    by_contra hK
    refine hH.1 ?_
    obtain ⟨c, hc1, hc2⟩ := brooks_set hH.connOn (S := range k) (by simpa using hd) hK
      (fun hO => by have := hO.2.2.2 v hv; omega)
    exact ⟨c, fun v hv => mem_range.mp (hc1 v hv), hc2⟩
  refine ⟨fun a ha b hb hab => hK a ha b hb hab, ?_⟩
  have h2 := hK.degIn_add_one hv
  have h3 := hd v hv
  omega

/-- A `k`-critical set (`k ≥ 3`) without a `(k+1)`-clique has a vertex of degree above `k`. -/
theorem Crit.exists_high {k : ℕ} (hk : 3 ≤ k) {H : Finset V} (hH : Crit G k H)
    (hK : ∀ K ⊆ H, ¬ G.IsNClique (k + 1) K) : ∃ v ∈ H, k < degIn G H v := by
  by_contra hno
  push Not at hno
  exact hK H Subset.rfl (hH.clique_of_degIn_le hk hno)

/-- A descendant without an 8-clique has a vertex of degree exactly 8. -/
theorem descendant_exists_high [Fintype V] {I W : Finset V} (hdeg : ∀ v, G.degree v ≤ 9)
    (hI : MaxIndep G I) (hIW : Disjoint I W) (hH : Crit G 7 (rest I W))
    (hK : ∀ K ⊆ rest I W, ¬ G.IsNClique 8 K) : ∃ v ∈ rest I W, degIn G (rest I W) v = 8 := by
  obtain ⟨v, hv, h⟩ := hH.exists_high (by omega) hK
  refine ⟨v, hv, ?_⟩
  rcases descendant_degrees hdeg hI hIW hH hv with h' | h' <;> omega

/-- **Brooks' theorem** for graphs: maximum degree at most `k`, `k ≥ 3`, and no `K_{k+1}`. -/
theorem colorable_of_brooks [Fintype V] {k : ℕ} (hk : 3 ≤ k) (hd : ∀ v, G.degree v ≤ k)
    (hK : G.CliqueFree (k + 1)) : G.Colorable k := by
  rw [← colOn_univ_iff]
  by_contra hno
  obtain ⟨H, -, hH⟩ := exists_crit univ hno
  exact hK H (hH.clique_of_degIn_le hk fun v _ => (degIn_le_degree H v).trans (hd v))

/-! ### Even cycles and diamonds in a Gallai set -/

omit [DecidableRel G.Adj] in
theorem GallaiForest.twoConn_cycle {D : Finset V} {p : ℕ → V} {r : ℕ} (hp : PathIn G D p r)
    (hadj : G.Adj (p r) (p 0)) : TwoConnOn G (seg p 0 r) := by
  refine ⟨connOn_of_root (r := p 0) (mem_seg.mpr ⟨0, le_rfl, Nat.zero_le _, rfl⟩) ?_, ?_⟩
  · intro v hv
    obtain ⟨i, h1, h2, rfl⟩ := mem_seg.mp hv
    exact reach_path h1 (fun k _ h4 => hp.adj k (by omega))
      (fun k h3 h4 => mem_seg.mpr ⟨k, h3, by omega, rfl⟩)
  · intro v hv
    obtain ⟨i, h1, h2, rfl⟩ := mem_seg.mp hv
    exact hp.conn_erase hadj h1 h2

theorem GallaiOn.mono {D E : Finset V} (hD : GallaiOn G D) (h : E ⊆ D) : GallaiOn G E :=
  fun B hB => hD B (hB.trans h)

/-- The vertex set of a cycle of even length in a Gallai set is a clique.  The cycle is
`p 0, …, p (n - 1)`; chords are allowed. -/
theorem GallaiOn.even_cycle {D : Finset V} (hD : GallaiOn G D) {n : ℕ} (hn : 4 ≤ n)
    (he : Even n) {p : ℕ → V} (hmem : ∀ i < n, p i ∈ D)
    (hadj : ∀ i, i + 1 < n → G.Adj (p i) (p (i + 1))) (hclose : G.Adj (p (n - 1)) (p 0))
    (hinj : ∀ i < n, ∀ j < n, p i = p j → i = j) : ∀ i < n, ∀ j < n, i ≠ j →
      G.Adj (p i) (p j) := by
  have hp : PathIn G D p (n - 1) := ⟨fun i hi => hmem i (by omega), fun i hi => hadj i (by omega),
    fun i hi j hj => hinj i (by omega) j (by omega)⟩
  have hcl : CliqueOn G (seg p 0 (n - 1)) := by
    refine (hD _ (hp.seg_subset 0) (twoConn_cycle hp hclose)).resolve_right fun hO => ?_
    have hcard : (seg p 0 (n - 1)).card = n := by
      rw [seg, card_image_of_injOn, Nat.card_Icc]; · omega
      intro i hi j hj hij
      have h1 := (mem_Icc.mp (mem_coe.mp hi)).2
      have h2 := (mem_Icc.mp (mem_coe.mp hj)).2
      exact hinj i (by omega) j (by omega) hij
    have := hO.1
    rw [hcard] at this
    exact (Nat.not_odd_iff_even.mpr he) this
  intro i hi j hj hij
  exact hcl _ (mem_seg.mpr ⟨i, by omega, by omega, rfl⟩) _ (mem_seg.mpr ⟨j, by omega, by omega, rfl⟩)
    fun h => hij (hinj i hi j hj h)

/-- `GallaiOn.even_cycle` for a family on `Fin n`, with successors taken modulo `n`. -/
theorem GallaiOn.even_cycle_fin {D : Finset V} (hD : GallaiOn G D) {n : ℕ} (hn : 4 ≤ n)
    (he : Even n) {p : Fin n → V} (hmem : ∀ i, p i ∈ D) (hinj : Function.Injective p)
    (hadj : ∀ i j : Fin n, j.val = (i.val + 1) % n → G.Adj (p i) (p j)) :
    CliqueOn G (univ.image p) := by
  have hpos : 0 < n := by omega
  let q : ℕ → V := fun i => p ⟨i % n, Nat.mod_lt _ hpos⟩
  have key := hD.even_cycle hn he (p := q) (fun i _ => hmem _)
    (fun i _ => hadj _ _ (by simp))
    (hadj _ _ (by
      change 0 % n = ((n - 1) % n + 1) % n
      rw [Nat.mod_eq_of_lt (show n - 1 < n by omega), show n - 1 + 1 = n by omega]; simp))
    (fun i hi j hj h => by
      have := congrArg Fin.val (hinj h)
      simpa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using this)
  intro a ha b hb hab
  obtain ⟨i, -, rfl⟩ := mem_image.mp ha
  obtain ⟨j, -, rfl⟩ := mem_image.mp hb
  have := key i.val i.isLt j.val j.isLt (fun h => hab (by rw [Fin.ext h]))
  simpa [q, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using this

/-- `GallaiOn.even_cycle` for a list of distinct vertices. -/
theorem GallaiOn.even_cycle_list {D : Finset V} (hD : GallaiOn G D) {l : List V}
    (hn : 4 ≤ l.length) (he : Even l.length) (hmem : ∀ v ∈ l, v ∈ D) (hnd : l.Nodup)
    (hadj : l.IsChain G.Adj) (hne : l ≠ []) (hclose : G.Adj (l.getLast hne) (l.head hne)) :
    CliqueOn G l.toFinset := by
  have key := hD.even_cycle_fin hn he (p := fun i : Fin l.length => l[i])
    (fun i => hmem _ (List.getElem_mem _))
    (fun i j h => Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h)) ?_
  · intro a ha b hb hab
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp ha)
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hb)
    exact key _ (mem_image.mpr ⟨⟨i, hi⟩, mem_univ _, rfl⟩) _
      (mem_image.mpr ⟨⟨j, hj⟩, mem_univ _, rfl⟩) hab
  · rintro ⟨i, hi⟩ ⟨j, hj⟩ h
    change G.Adj l[i] l[j]
    change j = (i + 1) % l.length at h
    rcases Nat.lt_or_ge (i + 1) l.length with h' | h'
    · rw [Nat.mod_eq_of_lt h'] at h
      subst h
      exact (List.isChain_iff_getElem.mp hadj) i h'
    · obtain rfl : i = l.length - 1 := by omega
      rw [show l.length - 1 + 1 = l.length by omega, Nat.mod_self] at h
      subst h
      rw [List.getLast_eq_getElem, List.head_eq_getElem] at hclose
      exact hclose

/-- A Gallai set contains no induced diamond. -/
theorem GallaiOn.no_diamond {D : Finset V} (hD : GallaiOn G D) {p q r s : V} (hp : p ∈ D)
    (hq : q ∈ D) (hr : r ∈ D) (hs : s ∈ D) (pq : G.Adj p q) (pr : G.Adj p r) (qr : G.Adj q r)
    (ps : G.Adj p s) (qs : G.Adj q s) (hrs : r ≠ s) : G.Adj r s := by
  refine hD.even_cycle_list (l := [p, r, q, s]) (by simp) ⟨2, rfl⟩ ?_ ?_ ?_ (by simp) ?_
    r (by simp) s (by simp) hrs
  · simp [hp, hq, hr, hs]
  · simp [pq.ne, pr.ne, ps.ne, qr.ne', hrs, qs.ne]
  · simp [pr, qr.symm, qs]
  · simpa using ps.symm

/-- A Gallai set contains no induced four-cycle `a b c d`: both diagonals are edges. -/
theorem GallaiOn.four_cycle {D : Finset V} (hD : GallaiOn G D) {a b c d : V} (ha : a ∈ D)
    (hb : b ∈ D) (hc : c ∈ D) (hd : d ∈ D) (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d)
    (da : G.Adj d a) (hac : a ≠ c) (hbd : b ≠ d) : G.Adj a c ∧ G.Adj b d := by
  have h := hD.even_cycle_list (l := [a, b, c, d]) (by simp) ⟨2, rfl⟩ (by simp [ha, hb, hc, hd])
    (by simp [ab.ne, hac, da.ne', bc.ne, hbd, cd.ne]) (by simp [ab, bc, cd]) (by simp)
    (by simpa using da)
  exact ⟨h a (by simp) c (by simp) hac, h b (by simp) d (by simp) hbd⟩

/-! ### End blocks -/

/-- `B` is an end block of `D`, attached at `b`: it is two-connected with at least two vertices, and
no vertex of `B` other than `b` has a neighbour in `D \ B`.  (`b` need not have one either: `D`
itself is an end block if it is two-connected.) -/
structure EndBlock (G : SimpleGraph V) (D B : Finset V) (b : V) : Prop where
  subset : B ⊆ D
  two_le : 2 ≤ B.card
  twoConn : TwoConnOn G B
  mem : b ∈ B
  closed : ∀ v ∈ B, v ≠ b → ∀ u ∈ D, G.Adj v u → u ∈ B

/-- In a Gallai set every end block is a clique or an odd cycle. -/
theorem EndBlock.clique_or_oddCycle {D B : Finset V} {b : V} (hB : EndBlock G D B b)
    (hD : GallaiOn G D) : CliqueOn G B ∨ OddCycleOn G B := hD B hB.subset hB.twoConn

/-- A vertex of an end block other than its attachment has all its neighbours in the block. -/
theorem EndBlock.degIn_eq {D B : Finset V} {b : V} (hB : EndBlock G D B b) {v : V} (hv : v ∈ B)
    (hvb : v ≠ b) : degIn G D v = degIn G B v := by
  refine le_antisymm (card_le_card fun u hu => ?_) (degIn_mono hB.subset v)
  obtain ⟨h1, h2⟩ := mem_anchors.mp hu
  exact mem_anchors.mpr ⟨hB.closed v hv hvb u h1 h2, h2⟩

namespace GallaiForest

open Classical in
/-- The component of `u` in `G[D] - c`, with `c` added back. -/
noncomputable def lobe (G : SimpleGraph V) (D : Finset V) (c u : V) : Finset V :=
  insert c ((D.erase c).filter fun v => Reach G (D.erase c) u v)

omit [DecidableRel G.Adj] in
theorem mem_lobe {D : Finset V} {c u v : V} :
    v ∈ lobe G D c u ↔ v = c ∨ (v ∈ D.erase c ∧ Reach G (D.erase c) u v) := by
  simp only [lobe, mem_insert, mem_filter]

omit [DecidableRel G.Adj] in
theorem lobe_subset {D : Finset V} {c u : V} (hc : c ∈ D) : lobe G D c u ⊆ D := by
  intro v hv
  rcases mem_lobe.mp hv with rfl | ⟨h, -⟩
  · exact hc
  · exact (mem_erase.mp h).2

omit [DecidableRel G.Adj] in
theorem lobe_conn {D : Finset V} (hD : ConnOn G D) {c u : V} (hc : c ∈ D) (hu : u ∈ D.erase c) :
    ConnOn G (lobe G D c u) := by
  have hin : ∀ v, Reach G (D.erase c) u v → Reach G (lobe G D c u) u v := by
    intro v h
    induction h with
    | refl => exact .refl
    | tail h1 h2 ih => exact ih.tail ⟨h2.1, mem_lobe.mpr (Or.inr ⟨h2.2, h1.tail h2⟩)⟩
  refine connOn_of_root (r := u) (mem_lobe.mpr (Or.inr ⟨hu, .refl⟩)) fun v hv => ?_
  rcases mem_lobe.mp hv with rfl | ⟨-, h⟩
  · obtain ⟨k, hk, w, hw, hwK, hkw⟩ := exists_crossing (C := (lobe G D v u).erase v) hD
      ((erase_subset _ _).trans (lobe_subset hc))
      ⟨u, mem_erase.mpr ⟨(mem_erase.mp hu).1, mem_lobe.mpr (Or.inr ⟨hu, .refl⟩)⟩⟩ hc
      (notMem_erase _ _)
    obtain ⟨hk1, hk2⟩ := mem_erase.mp hk
    have hk3 := ((mem_lobe.mp hk2).resolve_left hk1).2
    have hwv : w = v := by
      by_contra h
      have h1 : w ∈ D.erase v := mem_erase.mpr ⟨h, hw⟩
      exact hwK (mem_erase.mpr ⟨h, mem_lobe.mpr (Or.inr ⟨h1, hk3.tail ⟨hkw, h1⟩⟩)⟩)
    subst hwv
    exact (hin k hk3).tail ⟨hkw, hv⟩
  · exact hin v h

omit [DecidableRel G.Adj] in
/-- An end block of a lobe whose other vertices avoid `c` is an end block of `D`. -/
theorem endBlock_of_lobe {D B : Finset V} {c u b : V} (hc : c ∈ D)
    (hB : EndBlock G (lobe G D c u) B b)
    (hr : ∀ v ∈ B, v ≠ b → Reach G ((lobe G D c u).erase c) u v ∧ v ≠ c) :
    EndBlock G D B b ∧ ∀ v ∈ B, v ≠ b → Reach G (D.erase c) u v ∧ v ≠ c := by
  have h1 : ∀ v ∈ B, v ≠ b → Reach G (D.erase c) u v ∧ v ≠ c := fun v hv hvb =>
    ⟨Reach.mono (hr v hv hvb).1 (erase_subset_erase c (lobe_subset hc)), (hr v hv hvb).2⟩
  refine ⟨⟨hB.subset.trans (lobe_subset hc), hB.two_le, hB.twoConn, hB.mem, ?_⟩, h1⟩
  intro v hv hvb w hw hvw
  refine hB.closed v hv hvb w ?_ hvw
  by_cases hwc : w = c
  · exact mem_lobe.mpr (Or.inl hwc)
  · have h2 : w ∈ D.erase c := mem_erase.mpr ⟨hwc, hw⟩
    exact mem_lobe.mpr (Or.inr ⟨h2, (h1 v hv hvb).1.tail ⟨hvw, h2⟩⟩)

omit [DecidableRel G.Adj] in
/-- Every component of `G[D] - c` contains an end block of `D`, up to its attachment. -/
theorem endBlock_in_lobe (D : Finset V) (hD : ConnOn G D) {c u : V} (hc : c ∈ D)
    (hu : u ∈ D.erase c) : ∃ B b, EndBlock G D B b ∧
      ∀ v ∈ B, v ≠ b → Reach G (D.erase c) u v ∧ v ≠ c := by
  induction D using Finset.strongInduction generalizing c u with
  | H D ih =>
    have step : ∀ c ∈ D, ∀ u ∈ D.erase c, lobe G D c u ≠ D → ∃ B b, EndBlock G D B b ∧
        ∀ v ∈ B, v ≠ b → Reach G (D.erase c) u v ∧ v ≠ c := by
      intro c hc u hu hne
      obtain ⟨B, b, hB, hr⟩ := ih _ (Finset.ssubset_iff_subset_ne.mpr ⟨lobe_subset hc, hne⟩)
        (lobe_conn hD hc hu) (mem_lobe.mpr (Or.inl rfl))
        (mem_erase.mpr ⟨(mem_erase.mp hu).1, mem_lobe.mpr (Or.inr ⟨hu, .refl⟩)⟩)
      exact ⟨B, b, endBlock_of_lobe hc hB hr⟩
    by_cases hne : lobe G D c u = D
    swap
    · exact step c hc u hu hne
    have hall : ∀ v ∈ D, v ≠ c → Reach G (D.erase c) u v := by
      intro v hv hvc
      rw [← hne] at hv
      exact ((mem_lobe.mp hv).resolve_left hvc).2
    by_cases h2 : TwoConnOn G D
    · refine ⟨D, c, ⟨Subset.rfl, ?_, h2, hc, fun _ _ _ u hu _ => hu⟩,
        fun v hv hvc => ⟨hall v hv hvc, hvc⟩⟩
      exact one_lt_card.mpr ⟨c, hc, u, (mem_erase.mp hu).2, (mem_erase.mp hu).1.symm⟩
    · have : ∃ c' ∈ D, ¬ ConnOn G (D.erase c') := by
        by_contra hno
        push Not at hno
        exact h2 ⟨hD, hno⟩
      obtain ⟨c', hc', hno⟩ := this
      have hcc : c ≠ c' := by
        rintro rfl
        exact hno (connOn_of_root hu fun v hv => hall v (mem_erase.mp hv).2 (mem_erase.mp hv).1)
      have hcD : c ∈ D.erase c' := mem_erase.mpr ⟨hcc, hc⟩
      have : ∃ x ∈ D.erase c', ¬ Reach G (D.erase c') c x := by
        by_contra hn
        push Not at hn
        exact hno (connOn_of_root hcD hn)
      obtain ⟨x, hx, hcx⟩ := this
      obtain ⟨B, b, hB, hr⟩ := step c' hc' x hx (by
        intro h
        have h1 : c ∈ lobe G D c' x := by rw [h]; exact hc
        exact hcx (Reach.symm ((mem_lobe.mp h1).resolve_left hcc).2 hx))
      refine ⟨B, b, hB, fun v hv hvb => ?_⟩
      have hvc : v ≠ c := by
        rintro rfl
        exact hcx (Reach.symm (hr v hv hvb).1 hx)
      exact ⟨hall v (hB.subset hv) hvc, hvc⟩

end GallaiForest

omit [DecidableRel G.Adj] in
/-- A connected set with at least two vertices has an end block.  For any chosen `r ∈ D` it can be
taken so that `r` is not in it, except perhaps as its attachment. -/
theorem exists_endBlock {D : Finset V} (hD : ConnOn G D) (h2 : 2 ≤ D.card) {r : V} (hr : r ∈ D) :
    ∃ B b, EndBlock G D B b ∧ (r ∈ B → r = b) := by
  obtain ⟨u, hu, hur⟩ := exists_mem_ne (show 1 < D.card by omega) r
  obtain ⟨B, b, hB, h⟩ := endBlock_in_lobe D hD hr (mem_erase.mpr ⟨hur, hu⟩)
  refine ⟨B, b, hB, fun hrB => ?_⟩
  by_contra hne
  exact (h r hrB hne).2 rfl

omit [DecidableRel G.Adj] in
/-- A connected set that is not two-connected has two end blocks which, apart from their
attachments, are disjoint and have no edges between them. -/
theorem exists_two_endBlocks {D : Finset V} (hD : ConnOn G D) (h2 : ¬ TwoConnOn G D) :
    ∃ B₁ b₁ B₂ b₂, EndBlock G D B₁ b₁ ∧ EndBlock G D B₂ b₂ ∧
      ∀ v ∈ B₁, v ≠ b₁ → ∀ w ∈ B₂, w ≠ b₂ → v ≠ w ∧ ¬ G.Adj v w := by
  have : ∃ c ∈ D, ¬ ConnOn G (D.erase c) := by
    by_contra hno
    push Not at hno
    exact h2 ⟨hD, hno⟩
  obtain ⟨c, hc, hno⟩ := this
  unfold ConnOn at hno
  push Not at hno
  obtain ⟨u, hu, w, hw, huw⟩ := hno
  obtain ⟨B₁, b₁, h1, r1⟩ := endBlock_in_lobe D hD hc hu
  obtain ⟨B₂, b₂, h2, r2⟩ := endBlock_in_lobe D hD hc hw
  refine ⟨B₁, b₁, B₂, b₂, h1, h2, fun x hx hxb y hy hyb => ⟨?_, fun hxy => ?_⟩⟩
  · rintro rfl
    exact huw ((r1 x hx hxb).1.trans (Reach.symm (r2 x hy hyb).1 hw))
  · have h3 := (r2 y hy hyb).1
    exact huw (((r1 x hx hxb).1.tail ⟨hxy, Reach.mem h3 hw⟩).trans (Reach.symm h3 hw))

end BK9

end
