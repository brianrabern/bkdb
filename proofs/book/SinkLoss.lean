import SinkPairRow

/-! # The cost of losing old blanks in one exchange -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.V3.Partition Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t u : Sides V} {b : Bool} {K : Holds V}
    {D A B Q R Z W F : Finset V} {v w x y z i : V} {c : V → ℕ}

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) s) (cur : (P.chosen G r).current K s)
    (opt : P.FewBlanks G r K s b B c) (all : P.AllFixed G r K s b F)
    (sub : Z ⊆ B) (path : ReflTransGen (P.Move G r K b) s t)

include all path in
/-- Keep just the fixed vertices used by witnesses anywhere. Any
fixed deletions giving a colouring there suffice on the full side. -/
theorem AllFixed.restore (E : Finset V) (paint : ColOn G (slice G t b (F \ E)) 4) :
    ColOn G (t b \ E) 4 := by
  by_contra bad
  obtain ⟨W,k,J,l,q,_⟩ := exists_criticalOn bad
  have j : Witness G (t b) J W := ⟨k.trans sdiff_subset,l,q⟩
  apply j.critical.bad
  refine colOn_of_subgraph paint ?_ (fun _ _ _ _ e => j.edges e)
  intro v h
  obtain ⟨u,n⟩ := mem_sdiff.mp (k h)
  by_cases f : v ∈ fixed G t b
  · exact mem_union_right _ (mem_sdiff.mpr ⟨all.2 t path J W j (mem_inter.mpr ⟨h,f⟩),n⟩)
  exact mem_union_left _ (mem_sdiff.mpr ⟨u,f⟩)

include m sel sink opt all sub path
/-- Hold B minus Z blank. Restoring Z costs at least |Z| fixed
deletions at every position, regardless of the release colouring. -/
theorem FewBlanks.price (inc : A ⊆ F \ (B \ Z))
    (paint : ColOn G (slice G t b ((F \ (B \ Z)) \ A)) 4) :
    Z.card ≤ A.card ∧ ColOn G (t b \ ((B \ Z) ∪ A)) 4 := by
  have eq : (F \ (B \ Z)) \ A = F \ ((B \ Z) ∪ A) := by ext; simp; tauto
  rw [eq] at paint
  have g := all.restore path _ paint
  have le := opt.least t path _ ((union_subset (sdiff_subset.trans opt.sub)
    (inc.trans (sdiff_subset.trans all.1.sub))).trans (fixed_eq m sel sink path).ge) g
  have size := card_union_le (B \ Z) A
  have := card_sdiff_add_card_eq_card sub
  exact ⟨by omega,g⟩

theorem FewBlanks.stuck (big : 2 ≤ Z.card) : Stuck G t b (F \ (B \ Z)) := by
  let D := F \ (B \ Z)
  have f (A : Finset V) (k : A ⊆ D) (small : A.card < 2) :
      ¬ ColOn G (slice G t b (D \ A)) 4 := fun g =>
    small.not_ge (big.trans (opt.price m sel sink all sub path k g).1)
  refine ⟨by simpa using f ∅ (empty_subset _) (by simp),fun v l => ?_⟩
  simpa [sdiff_singleton_eq_erase] using f {v} (singleton_subset_iff.mpr l) (by simp)

omit sub in
/-- The old colours need not extend to the restored blanks. A
critical subgraph would have to use one of them, which suffices. -/
theorem FewBlanks.arrival (gone : ∀ z ∈ Z, ¬ Seen G (t b) z)
    (old : (t b).erase i ⊆ s b) :
    ColOn G ((slice G t b (F \ (B \ Z))).erase i) 4 := by
  by_contra bad
  obtain ⟨W,k,J,l,q,_⟩ := exists_criticalOn bad
  have df := all.1.sub.trans (fixed_eq m sel sink path).ge
  have side : slice G t b (F \ (B \ Z)) ⊆ t b :=
    union_subset sdiff_subset (sdiff_subset.trans (df.trans (filter_subset ..)))
  have j : Witness G (t b) J W := ⟨k.trans (erase_subset_erase i side |>.trans (erase_subset ..)),l,q⟩
  apply j.critical.bad
  refine colOn_of_subgraph (G := G) (S := s b \ B)
    ⟨c,opt.paint.bound,opt.paint.valid⟩ ?_ (fun _ _ _ _ e => j.edges e)
  intro v h
  obtain ⟨n,g⟩ := mem_erase.mp (k h)
  refine mem_sdiff.mpr ⟨old (mem_erase.mpr ⟨n,side g⟩),fun vb => ?_⟩
  have vf := (fixed_eq m sel sink path).ge (opt.sub vb)
  have l := (mem_union.mp g).resolve_left fun r => (mem_sdiff.mp r).2 vf
  exact (mem_sdiff.mp l).2 (mem_sdiff.mpr ⟨vb,fun h' => gone v h' ⟨J,W,j,h⟩⟩)

include cur in
/-- At most two old blanks can disappear. At equality each of four
pairs can replace the lost blanks in a new global optimum. -/
theorem FewBlanks.loss (ri : Release G (t b) i) (old : (t b).erase i ⊆ s b)
    (gone : ∀ z ∈ Z, ¬ Seen G (t b) z) :
    let D := F \ (B \ Z)
    Z.card ≤ 1 ∨ (Z.card = 2 ∧ ∃ Q d a, PairRow G t b D Q i d a ∧
      (Q.biUnion (anchors G D)).card = 8 ∧
      (∀ z ∈ Q.biUnion (anchors G D), ∀ w ∈ Q.biUnion (anchors G D),
        Reach G D z w → w = z) ∧
      ∀ x ∈ Q, ∃ e, P.FewBlanks G r K t b ((B \ Z) ∪ anchors G D x) e) := by
  intro D
  by_cases le : Z.card ≤ 1
  · exact .inl le
  have big : 2 ≤ Z.card := by omega
  obtain ⟨d,h,e⟩ := opt.arrival m sel sink all path gone old
  have now := (lift_path cur path).choose
  have same := fixed_eq m sel sink path
  have df : D ⊆ fixed G t b := (sdiff_subset.trans all.1.sub).trans same.ge
  have stop := opt.stuck m sel sink all sub path big
  obtain ⟨Q,a,p⟩ := stop.pair_row m sel now df ri ⟨h,e⟩
  have ht := all.1.along same (sink _ path)
  have low (v) (k : v ∈ D) : degIn G (slice G t b D) v ≤ 4 := by
    have i : slice G t b D ⊆ slice G t b F := union_subset_union Subset.rfl sdiff_subset
    exact (degIn_mono i v).trans ((Nat.le_add_right ..).trans
      (ht.degree m sel (sink_again sink path) now (mem_sdiff.mp k).1).le)
  obtain ⟨eight,sep⟩ := p.separated m sel now df stop low
  have bound (x) (k : x ∈ Q) := opt.price m sel sink all sub path
    (show anchors G D x ⊆ D from filter_subset ..) (p.repair x k)
  have eq : Z.card = 2 := le_antisymm ((bound i p.here).1.trans (p.pairs i p.here).le) big
  refine .inr ⟨eq,Q,d,a,p,eight,sep,fun x k => ?_⟩
  obtain ⟨f,l,g⟩ := (bound x k).2
  refine ⟨f,(union_subset (sdiff_subset.trans (opt.sub.trans same.ge))
    ((filter_subset ..).trans df)),⟨l,g⟩,fun u j A subA col => ?_⟩
  have := opt.least u (path.trans j) A subA col
  have := card_sdiff_add_card_eq_card sub
  exact (card_union_le _ _).trans (by rw [p.pairs x k]; omega)

#print axioms FewBlanks.loss
end ThreeEdges.Support.Policy
