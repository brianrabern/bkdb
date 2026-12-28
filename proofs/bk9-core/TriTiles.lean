import TriSigned

/-! A color which is available at every low vertex of a blocked
component requires a tiling. On forests this is a perfect matching. -/
namespace Reopen.Door.Clear.Tri.Signed
open SimpleGraph Finset Function BK9 BK9.GallaiForest
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q R U A B : Finset V} {x y z u v i j k r : V} {L : V → Finset ℕ} {w : V → ℤ}

inductive Tiled (G : SimpleGraph V) : Finset V → Prop where
  | empty : Tiled G ∅
  | tile {U : Finset V} : 2 ≤ #U → TwoConnOn G U → Tiled G U
  | join {A B : Finset V} : Disjoint A B → Tiled G A → Tiled G B → Tiled G (A ∪ B)

def uses (U : Finset V) (L : V → Finset ℕ) (c : ℕ) := U.filter fun x => c ∈ L x

omit [Fintype V] [DecidableRel G.Adj] in
theorem Balanced.conn (p : Balanced G w U) : ConnOn G U := by
  induction p with
  | point x => intro a ma b mb; rw [mem_singleton.mp ma,mem_singleton.mp mb]
  | block _ t _ => exact t.1
  | @cut U A B v P _ _ a b =>
    apply connOn_of_root (P.sub P.mem)
    intro y m
    rw [← P.join] at m
    rcases mem_union.mp m with l|l
    · exact Reach.mono (a _ P.mem _ l) P.sub
    exact Reach.mono (b _ P.rev.mem _ l) P.rev.sub

omit [Fintype V] in
theorem tiles (p : Balanced G w U) (sz : ∀ x ∈ U, degIn G U x ≤ #(L x))
    (bad : ¬ListCol G U L) (c : ℕ) : Tiled G (uses U L c) := by
  induction p generalizing L with
  | point x =>
    have n : c ∉ L x := by
      intro m
      apply bad
      refine ⟨fun _ => c,by simpa using m,?_⟩
      intro a ma b mb e
      exact (e.ne ((mem_singleton.mp ma).trans (mem_singleton.mp mb).symm)).elim
    have e : uses {x} L c = ∅ := eq_empty_iff_forall_notMem.mpr fun y m =>
      n ((mem_singleton.mp (mem_filter.mp m).1) ▸ (mem_filter.mp m).2)
    rw [e]
    exact .empty
  | @block U ne t z =>
    obtain ⟨S,d⟩ := lists_equal t ne sz bad
    by_cases h : c ∈ S
    · have eq : uses U L c = U := filter_true_of_mem fun _ m => (d _ m).1.symm ▸ h
      rw [eq]
      apply Tiled.tile _ t
      obtain ⟨x,m⟩ := ne
      have e := (d x m).2
      obtain ⟨y,l,a⟩ := degIn_pos_iff.mp (show 0 < degIn G U x from e.symm ▸ card_pos.mpr ⟨c,h⟩)
      exact one_lt_card.mpr ⟨x,m,y,l,a.ne⟩
    have eq : uses U L c = ∅ := eq_empty_iff_forall_notMem.mpr (fun x m =>
      h ((d _ (mem_filter.mp m).1).1 ▸ (mem_filter.mp m).2))
    rw [eq]
    exact .empty
  | @cut U A B v P l r a b =>
    have conn := (Balanced.cut P l r).conn
    obtain ⟨sep,s⟩ := exactSplit P conn sz bad
    have e : uses U L c = uses A (restrictAt G A L v) c ∪ uses B (restrictAt G B L v) c := by
      ext x
      simp only [uses,mem_filter,mem_union]
      unfold restrictAt
      by_cases d : x = v
      · subst x
        simp only [update_self,P.mem,P.rev.mem,P.sub P.mem,true_and]
        rw [← mem_union,partition P bad]
      rw [update_of_ne d,update_of_ne d,← P.join,mem_union]
      tauto
    have dis : Disjoint (uses A (restrictAt G A L v) c) (uses B (restrictAt G B L v) c) := by
      apply Finset.disjoint_left.mpr
      intro x h k
      have eq := mem_inter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp k).1⟩
      rw [P.meet,mem_singleton] at eq
      subst x
      simp only [uses,mem_filter] at h k
      simp only [restrictAt,update_self] at h k
      exact Finset.disjoint_left.mp sep h.2 k.2
    rw [e]
    exact .join dis (a s (fails P.mem)) (b (exactSplit P.rev conn sz bad).2 (fails P.rev.mem))


theorem allBalanced (m : U ∈ pieces G) : Balanced G (fun _ => 0) U := by
  obtain ⟨x,l,rfl⟩ := mem_image.mp m
  exact weightOfBlocks (linked l) ⟨x,inRegion.mpr .refl⟩ (by simp)

def survives (G : SimpleGraph V) [DecidableRel G.Adj] (M U : Finset V) :=
  (∀ x ∈ U, degIn G M x ≤ 1) ∧ Tiled G (U.filter fun x => degIn G M x = 0)

theorem survivesOfFailure (cap : Cap G) (m : U ∈ pieces G) {M : Finset V} {f : V → ℕ}
    (sub : M ⊆ highs G) (fixed : ∀ x ∈ highs G, f x = 3 ↔ x ∈ M)
    (bad : ¬ListCol G U (lists G f)) : survives G M U := by
  have sz := fun x h => (available (f := f) cap m (x := x) h).1
  have p := allBalanced m
  constructor
  · intro x l
    have inj := (available (f := f) cap m l).2 (le_of_not_gt fun t =>
      bad (listCol_of_surplus p.conn sz l t))
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨s,e⟩ := mem_anchors.mp ha
    obtain ⟨t,r⟩ := mem_anchors.mp hb
    exact inj (mem_anchors.mpr ⟨sub s,e⟩) (mem_anchors.mpr ⟨sub t,r⟩)
      (((fixed a (sub s)).mpr s).trans ((fixed b (sub t)).mpr t).symm)
  have e : U.filter (fun x => degIn G M x = 0) = uses U (lists G f) 3 := by
    apply filter_congr
    intro x _
    have k : 3 ∈ (anchors G (highs G) x).image f ↔ 0 < degIn G M x := by
      rw [degIn_pos_iff]
      constructor
      · intro l
        obtain ⟨y,a,r⟩ := mem_image.mp l
        obtain ⟨s,j⟩ := mem_anchors.mp a
        exact ⟨y,(fixed y s).mp r,j⟩
      rintro ⟨y,s,j⟩
      exact mem_image.mpr ⟨y,mem_anchors.mpr ⟨sub s,j⟩,(fixed y (sub s)).mpr s⟩
    rw [lists,mem_sdiff,k,mem_range]
    omega
  rw [e]
  exact tiles p sz bad 3

/-- Test any independent choice of fourth-colored highs; all the other
highs can use an arbitrary proper coloring from the first three colors. -/
theorem fourth (cap : Cap G) (cov : ∀ x, G.degree x = 5 → ∃ Q, x ∈ Q ∧ Triple G Q)
    (M : Finset V) (sub : M ⊆ highs G) (ind : ∀ x ∈ M, ∀ y ∈ M, ¬G.Adj x y)
    (kill : ∀ U ∈ pieces G, ¬survives G M U) : G.Colorable 4 := by
  obtain ⟨g,F⟩ := (fullMenu cov).start
  have h := (fullMenu cov).paint F
  have three (x) (m : x ∈ highs G) : g x < 3 := by
    obtain ⟨Q,a,t⟩ := cov _ (mem_filter.mp m).2
    obtain ⟨p,l,e⟩ := F _ t
    rw [e x a]
    exact (shape t.size l).1 x a
  let f := fun x => if x ∈ M then (3 : ℕ) else g x
  have fx (x) (m : x ∈ highs G) : f x = 3 ↔ x ∈ M := by simp [f,(three x m).ne]
  have paint : Paint G f := by
    constructor
    · intro x m; unfold f; split
      · decide
      exact h.1 x m
    intro x m y n e
    unfold f
    split <;> split
    · exact (ind _ (by assumption) _ (by assumption) e).elim
    · exact (three y n).ne.symm
    · exact (three x m).ne
    exact h.2 x m y n e
  exact finish paint fun U m => by_contra fun b => kill U m (survivesOfFailure cap m sub fx b)

theorem noTiles (cap : Cap G) (cov : ∀ x, G.degree x = 5 → ∃ Q, x ∈ Q ∧ Triple G Q)
    (kill : ∀ U ∈ pieces G, ¬Tiled G U) : G.Colorable 4 := by
  apply fourth cap cov ∅ (empty_subset _) (by simp)
  intro U m p
  apply kill _ m
  simpa [degIn,anchors] using p.2


/-- Only tiled components with zero total weight need a permutation. -/
theorem tiledTest (cap : Cap G) (cov : ∀ x, G.degree x = 5 → ∃ Q, x ∈ Q ∧ Triple G Q)
    (W : Weights V) (bal : ∀ U ∈ pieces G, Balanced G (W U) U)
    (peel : ∀ S ⊆ (zeros G W).filter (Tiled G), S.Nonempty →
      ∃ Q, Triple G Q ∧ Removable G W Q S) : G.Colorable 4 := by
  have rule (S) (sub : S ⊆ (zeros G W).filter (Tiled G)) (ne : S.Nonempty) :
      ∃ Q, Triple G Q ∧ Light G six W Q S := by
    obtain ⟨Q,T,m,k⟩ := peel S sub ne
    have e : S.filter (uneven G W Q) = affected G six W Q S :=
      filter_congr fun _ _ => (active_iff T.size).symm
    rw [e] at m k
    refine ⟨Q,T,m,?_⟩
    rw [sixSize T.size]
    exact (sum_le_sum fun _ l => feeBound T.size (mem_filter.mp l).2).trans_lt k
  obtain ⟨f,F,h⟩ := strip (fullMenu cov) W rule
  have spare (y) (l : y ∈ highs G) : f y ≠ 3 := by
    obtain ⟨Q,m,T⟩ := cov _ (mem_filter.mp l).2
    obtain ⟨g,t,d⟩ := F _ T
    rw [d _ m]
    exact ((shape T.size t).1 _ m).ne
  apply finish ((fullMenu cov).paint F)
  intro U m
  by_contra bad
  have b := forced cap m (bal U m) bad
  have z : (∑ x ∈ U, W U x) = 0 := by
    rw [← b 3 (by decide)]
    exact sum_eq_zero fun y l => ite_eq_right (spare y l)
  have t := survivesOfFailure cap m (empty_subset (highs G))
    (fun y l => by simp [spare y l]) bad
  have tile : Tiled G U := by simpa [degIn,anchors] using t.2
  exact h U (mem_filter.mpr ⟨mem_filter.mpr ⟨m,z⟩,tile⟩) b

end Reopen.Door.Clear.Tri.Signed
