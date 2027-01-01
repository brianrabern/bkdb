import SinkTestLink

/-! # A common colouring with blanks, at arbitrary distance in the sink -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.V3.Partition Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t u : Sides V} {b : Bool} {K : Holds V}
    {D A B Q R Z W F : Finset V} {v w x y z i : V} {c : V → ℕ}

variable {a : ℕ} {d : V → ℕ} (p : PairRow G s b D Q i c a)
variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) s) (cur : (P.chosen G r).current K s)
    (path : ReflTransGen (P.Move G r K b) s t)
    (h : P.Trim G r K s b F) (sub : D ⊆ F)
    (stop : Stuck G s b D) (now : Stuck G t b D) (keep : Q ⊆ t b)
include m sel sink cur path h sub stop now keep p

theorem PairRow.obstructions {J : SimpleGraph V}
    (j : Witness G (t b) J W) (inside : W ⊆ slice G t b D) (miss : ¬ Q ⊆ W) :
    let Y := slice G t b D
    let E := (Y \ Q) \ attached G D Q
    (∀ v ∈ E, degIn G (Y \ Q) v ≤ 5) ∧ ∃ L, FourTests G D Q Y c L := by
  intro Y E
  have frame := (p.test m sel sink cur path h sub stop now keep).1
  have df := sub.trans h.sub
  have dt := df.trans (fixed_eq m sel sink path).ge
  have side : Y ⊆ t b := union_subset sdiff_subset (dt.trans (filter_subset ..))
  have cap (v) (l : v ∈ E) : degIn G (Y \ Q) v ≤ 5 := by
    have i := (mem_sdiff.mp l).1
    rcases mem_union.mp (mem_sdiff.mp i).1 with k|k
    · have r : Release G (t b) v := by_contra fun n =>
        (mem_sdiff.mp k).2 (mem_filter.mpr ⟨(mem_sdiff.mp k).1,n⟩)
      have next := (lift_path cur path).choose
      exact (degIn_mono (sdiff_subset.trans side) v).trans
        ((next.1.1.1 b).1.opposite (m.degree_le _) r.1 r.2).1.le
    exact (degIn_mono sdiff_subset v).trans ((frame.low _ k).trans (by decide))
  have mono (z) (l : z ∈ Q.biUnion (anchors G D)) : c z = a := by
    obtain ⟨u,k,j⟩ := mem_biUnion.mp l
    exact p.mono _ k _ j
  refine ⟨cap,frame.tests (p.old df) mono ?_⟩
  intro f paint same
  apply miss
  intro x k
  by_contra n
  exact j.critical.bad (colOn_of_subgraph (p.restore_row frame paint same k)
    (fun _ l => mem_erase.mpr ⟨fun e => n (e ▸ l),inside l⟩) (fun _ _ _ _ e => j.edges e))

theorem PairRow.corridor :
    let Y := slice G t b D
    let E := (Y \ Q) \ attached G D Q
    ∀ A ⊆ E, ConnOn G A → (∀ v ∈ A, v ∈ D ∨ degIn G E v ≤ 3) →
      ∀ S ⊆ A, S.card ≤ 3 → (∀ v ∈ S, degIn G E v ≤ 3) →
      ∀ d, FourOn G (E \ S) d →
      (∀ v ∈ attached G D Q, ∀ y ∈ E \ S, G.Adj v y → c v ≠ d y) →
      ∀ J W, Witness G (t b) J W → W ⊆ Y → Q ⊆ W := by
  intro Y E A ae cn low S sa few small f paint ok J W j inside
  by_contra miss
  obtain ⟨cap,L,tests⟩ := p.obstructions m sel sink cur path h sub stop now keep j inside miss
  have l (v) (k : v ∈ A) : degIn G (Y \ Q) v ≤ 4 ∨ degIn G E v ≤ 3 :=
    (low _ k).imp_left fun r => (degIn_mono sdiff_subset v).trans (tests.frame.low _ r)
  have := tests.thin cap (tests.hit paint ok) sa ae l small cn
  omega

/-- Every escaping witness supplies a path. Every path in E, even
one outside the witness, has to pass the same four tests. -/
theorem PairRow.crossing {J : SimpleGraph V}
    (j : Witness G (t b) J W) (inside : W ⊆ slice G t b D) (miss : ¬ Q ⊆ W) :
    let Y := slice G t b D
    let U := attached G D Q
    let E := (Y \ Q) \ U
    ∀ x ∈ E, ∀ y ∈ E, degIn G E x ≤ 3 → degIn G E y ≤ 3 →
      ∀ d, FourOn G (E \ {x,y}) d →
      (∀ v ∈ U, ∀ z ∈ E \ {x,y}, G.Adj v z → c v ≠ d z) →
      x ∈ W ∧ y ∈ W ∧ Reach J (W ∩ E) x y ∧
      ∀ A ⊆ E, x ∈ A → y ∈ A → Reach G A x y →
        (∃ v ∈ A, degIn G E v = 5) ∨
        ∃ f : V → V, Set.InjOn f ↑Q ∧ ∀ i ∈ Q, f i ∈ A ∧ f i ≠ x ∧ f i ≠ y ∧
          degIn G (Y \ Q) (f i) = 5 ∧ (anchors G U (f i)).Nonempty ∧
          anchors G U (f i) = anchors G (wing G D i) (f i) ∧
          Set.InjOn c ↑(anchors G U (f i)) := by
  intro Y U E x xe y ye lo hi f paint ok
  obtain ⟨cap,L,tests⟩ := p.obstructions m sel sink cur path h sub stop now keep j inside miss
  obtain ⟨hit,l,r,walk⟩ := tests.linked cap j inside miss xe ye lo hi paint ok
  refine ⟨l,r,walk,fun A ae ax ay w => ?_⟩
  by_cases full : ∃ v ∈ A, degIn G E v = 5
  · exact Or.inl full
  right
  apply tests.four_stops cap hit ae ax ay lo hi w
  intro v k
  have b := (degIn_mono (G := G) (show E ⊆ Y \ Q from sdiff_subset) v).trans (cap v (ae k))
  have n : degIn G E v ≠ 5 := fun e => full ⟨v,k,e⟩
  change degIn G E v ≤ 4
  omega

#print axioms PairRow.corridor
#print axioms PairRow.crossing
end ThreeEdges.Support.Policy
