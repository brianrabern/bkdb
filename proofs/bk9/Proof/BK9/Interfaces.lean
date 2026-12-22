import BK9.Descent
import BK9.Reconfiguration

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

omit [Fintype V] in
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
