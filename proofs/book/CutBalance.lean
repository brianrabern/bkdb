import CutChildren
import BookProof

/-! # Reducing both bounds to graphs without a proper four-edge cut -/
namespace ThreeEdges.Cut
open Finset SimpleGraph BK9 BK9.V3 TwoExits
variable {V : Type} [DecidableEq V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] {S U D A B : Finset V} {z : V}

structure Core (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Prop where
  crit : CriticalOn G S
  degree : ∀ v ∈ S, degIn G S v ≤ 5
  cluster : HighClusters G S
  pair : NoPair G S

omit [DecidableRel G.Adj] in
/-- A retraction with only low vertices in the image of the discarded
shore preserves absence of separating pairs. Both tips of any such
pair would have to be high and thus have singleton fibres. -/
private theorem retract [Finite V] (p : NoPair G S) (sub : U ⊆ S) (h : CriticalOn H U)
    (capH : ∀ x ∈ U, degIn H U x ≤ 5)
    (f : V → V) (into : ∀ i ∈ S, f i ∈ U) (fix : ∀ i ∈ U, f i = i)
    (simple : ∀ i ∈ S, degIn H U (f i) = 5 → f i = i)
    (edge : ∀ i ∈ S, ∀ j ∈ S, G.Adj i j → f i = f j ∨ H.Adj (f i) (f j)) :
    NoPair H U := by
  classical
  intro x hx y hy ne
  by_contra n
  obtain ⟨_,_,_,_,j,l,r,_,_⟩ := h.ore_split hx hy ne n
  obtain ⟨dx,dy,_⟩ := j.critical_degrees l r (capH _ hx) (capH _ hy)
  apply n
  have lift : (U.erase x).erase y ⊆ (S.erase x).erase y :=
    erase_subset_erase _ (erase_subset_erase _ sub)
  have down (w) (i : w ∈ (S.erase x).erase y) : f w ∈ (U.erase x).erase y := by
    obtain ⟨ny,k⟩ := mem_erase.mp i
    obtain ⟨nx,ws⟩ := mem_erase.mp k
    refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,into _ ws⟩⟩
    · intro e
      exact ny ((simple _ ws (e.symm ▸ dy)).symm.trans e)
    intro e
    exact nx ((simple _ ws (e.symm ▸ dx)).symm.trans e)
  intro u hu v hv
  have a : f u = u := fix _ (mem_erase.mp (mem_erase.mp hu).2).2
  have b : f v = v := fix _ (mem_erase.mp (mem_erase.mp hv).2).2
  have reach (w) (path : Relation.ReflTransGen
      (fun i k => G.Adj i k ∧ k ∈ (S.erase x).erase y) u w) :
      w ∈ (S.erase x).erase y ∧ Relation.ReflTransGen
        (fun i k => H.Adj i k ∧ k ∈ (U.erase x).erase y) (f u) (f w) := by
    induction path with
    | refl => exact ⟨lift hu,.refl⟩
    | tail _ step ih =>
      refine ⟨step.2,?_⟩
      rcases edge _ (mem_erase.mp (mem_erase.mp ih.1).2).2 _
          (mem_erase.mp (mem_erase.mp step.2).2).2 step.1 with e|e
      · rw [← e]; exact ih.2
      exact ih.2.tail ⟨e,down _ step.2⟩
  simpa only [a,b] using (reach v (p _ (sub hx) _ (sub hy) ne u (lift hu) v (lift hv))).2

private theorem child [Finite V] (c : Core G S) (sub : U ⊆ S) (h : CriticalOn H U)
    (same : ∀ x ∈ D, degIn H U x = degIn G S x)
    (keep : ∀ i ∈ D, ∀ j ∈ D, H.Adj i j ↔ G.Adj i j)
    (low : ∀ i ∈ U, i ∉ D → degIn H U i ≤ 4)
    (f : V → V) (into : ∀ i ∈ S, f i ∈ U) (fix : ∀ i ∈ U, f i = i)
    (outside : ∀ i ∈ S, f i ∈ D → f i = i)
    (edge : ∀ i ∈ S, ∀ j ∈ S, G.Adj i j → f i = f j ∨ H.Adj (f i) (f j)) :
    Core H U ∧ (SparseFours G S →
      (∀ Q ⊆ D, Q.card = 4 → CliqueOn G Q → (∀ i ∈ Q, HighAt G S i) →
      ∀ i ∈ U, i ∉ D → degIn H Q i ≤ 1) → SparseFours H U) := by
  have hi {i} (a : HighAt H U i) : i ∈ D ∧ HighAt G S i := by
    have k : i ∈ D := by
      by_contra no
      have := low i a.1 no
      exact (show 4 < degIn H U i by rw [a.2]; decide).not_ge this
    exact ⟨k,sub a.1,(same i k).symm.trans a.2⟩
  have capH (i) (a : i ∈ U) : degIn H U i ≤ 5 := by
    by_cases d : i ∈ D
    · rw [same i d]; exact c.degree _ (sub a)
    exact (low i a d).trans (by decide)
  refine ⟨⟨h,capH,?_,retract c.pair sub h capH f into fix
    (fun i a k => outside i a (hi (i := f i) ⟨into i a,k⟩).1) edge⟩,?_⟩
  · intro x y w a b t ne e g
    exact (keep x (hi a).1 y (hi b).1).mpr (c.cluster x y w (hi a).2 (hi b).2 (hi t).2 ne
      ((keep x (hi a).1 w (hi t).1).mp e) ((keep y (hi b).1 w (hi t).1).mp g))
  intro sparse sp Q n clique all i iu out
  have qd : Q ⊆ D := fun x a => (hi (all x a)).1
  have old : CliqueOn G Q := fun x a y b ne => (keep x (qd a) y (qd b)).mp (clique x a y b ne)
  have highs := fun x a => (hi (all x a)).2
  by_cases k : i ∈ D
  · have eq : degIn H Q i = degIn G Q i :=
      congrArg card (filter_congr fun j a => keep i k j (qd a))
    rw [eq]; exact sparse Q n old highs i (sub iu) out
  exact sp Q qd n old highs i iu k

variable [Finite V] (c : Core G S) (m : MonoCut G S A B z)
include c m
local notation "T" => ends G A B

theorem left [DecidableRel (cap G B).Adj] : Core (cap G B) (A ∪ T) ∧
    (SparseFours G S → SparseFours (cap G B) (A ∪ T)) := by
  obtain ⟨w,wb,zw⟩ := m.touch
  have wt : w ∈ T := terminal.mpr ⟨wb,z,m.hz,zw⟩
  let f (x : V) := if x ∈ A ∪ T then x else w
  have fix (x) (i : x ∈ A ∪ T) : f x = x := ite_eq_left i
  have term {x} (b : x ∈ B) : f x ∈ T := by
    unfold f
    split
    next i => exact (mem_union.mp i).resolve_left (disjoint_right.mp m.dis b)
    exact wt
  have out {x} (i : x ∈ A ∪ T) (no : x ∉ A) : x ∈ T := (mem_union.mp i).resolve_left no
  have extra : ∀ Q ⊆ A, Q.card = 4 → CliqueOn G Q → (∀ i ∈ Q, HighAt G S i) →
      ∀ i ∈ A ∪ T, i ∉ A → degIn (cap G B) Q i ≤ 1 := by
    intro Q sub _ _ _ i iu n
    refine le_trans ?_ (m.one c.crit (within (out iu n)))
    apply card_le_card
    intro j hj
    obtain ⟨k,e⟩ := mem_anchors.mp hj
    exact mem_anchors.mpr ⟨sub k,e.resolve_right (fun r => disjoint_left.mp m.dis (sub k) r.2.1)⟩
  refine And.imp_right (fun keep sp => keep sp extra) (child (D := A) c (union_subset m.left (within.trans m.right))
    (critical m c.crit) (fun _ a => kept m a) ?_
    (fun _ i n => tip m c.crit (out i n)) f ?_ fix ?_ ?_)
  · intro i a j _
    exact ⟨fun e => e.resolve_right (fun r => disjoint_left.mp m.dis a r.1),Or.inl⟩
  · intro i _
    unfold f
    split
    · assumption
    exact mem_union_right _ wt
  · intro i _ k
    by_cases a : i ∈ A ∪ T
    · exact fix _ a
    have eq : f i = w := ite_eq_right a
    exact (disjoint_right.mp m.dis wb (eq ▸ k)).elim
  · intro i hi j hj e
    have link {x y} (a : x ∈ A) (s : y ∈ S) (g : G.Adj x y) : f y = y :=
      fix y (mem_union.mpr ((mem_union.mp (m.cov.le s)).imp_right
        (fun b => terminal.mpr ⟨b,x,a,g⟩)))
    rcases mem_union.mp (m.cov.le hi) with ai|bi
    · rw [fix _ (mem_union_left _ ai),link ai hj e]; exact .inr (.inl e)
    rcases mem_union.mp (m.cov.le hj) with aj|bj
    · rw [fix _ (mem_union_left _ aj),link aj hi e.symm]; exact .inr (.inl e)
    exact or_iff_not_imp_left.mpr fun n => .inr ⟨within (term bi),within (term bj),n⟩

theorem right [DecidableRel (foldGraph G S B z).Adj] :
    Core (foldGraph G S B z) (insert z B) := by
  have new {i} (a : i ∈ insert z B) (b : i ∉ B) : i = z := (mem_insert.mp a).resolve_right b
  refine (child (D := B) c (insert_subset (m.left m.hz) m.right)
    (m.critical c.crit) (fun _ i => m.preserved c.crit i)
    (fun _ i _ j => foldGraph.interior m.right m.out i j) ?_ (foldTo B z)
    (fun _ _ => foldTo.mem ..) ?_ (fun _ _ i => (foldGraph.preimage m.out i rfl).symm)
    (fun _ i _ j e => or_iff_not_imp_left.mpr (foldGraph.mapped i j e))).1
  · intro i hi n
    rw [new hi n,m.degree c.crit]
  intro i hi
  rcases mem_insert.mp hi with rfl|b
  · exact foldTo.outside m.out
  exact foldTo.inside b

omit c m in
def Reduced (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Prop :=
  ∀ A B z, MonoCut G S A B z → 1 < A.card → 4 < B.card → False

/-- A set that can be isolated cheaply is contained in a clique of lows. -/
def Small (G : SimpleGraph V) [DecidableRel G.Adj] (S D : Finset V) : Prop :=
  CliqueOn G D ∧ ∀ i ∈ D, degIn G S i = 4

def FiveAcross (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Prop :=
  ∀ A B X, S = (A ∪ B) ∪ X → Disjoint A B → Disjoint (A ∪ B) X →
    (∀ x ∈ X, degIn G S x = 4) → ¬ Small G S A → ¬ Small G S B →
    5 ≤ crossing G A B + X.card

omit [Finite V] in
private theorem sides (r : Reduced G S) : Small G S A ∨ Small G S B := by
  by_cases a : 1 < A.card
  · right
    have n : B.card = 4 := by
      have k := card_le_card (within : ends G A B ⊆ B)
      rw [four m c.crit] at k
      exact le_antisymm (le_of_not_gt (r A B z m a)) k
    classical
    have size : (insert z B).card = 5 := by rw [card_insert_of_notMem m.out,n]
    have cl := (m.critical c.crit).five_clique size
    refine ⟨fun i hi j hj ne => (foldGraph.interior m.right m.out hi hj).mp
      (cl i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) ne),?_⟩
    intro i hi
    have le := degIn_card (G := foldGraph G S B z) (show i ∈ insert z B from mem_insert_of_mem hi)
    rw [size,m.preserved c.crit hi] at le
    exact le_antisymm (by omega) (c.crit.min_degree (m.right hi))
  left
  have one := card_le_one.mp (le_of_not_gt a)
  refine ⟨fun i hi j hj n => (n (one i hi j hj)).elim,?_⟩
  intro i hi
  have sing : A = {i} := eq_singleton_iff_unique_mem.mpr ⟨hi,fun j hj => one j hj i hi⟩
  have deg := m.four
  rw [crossing_comm,sing,crossing,sum_singleton] at deg
  rw [m.cov,degIn_union m.dis,sing,deg]
  simp [degIn,anchors]

omit m [Finite V] in
theorem five_across (r : Reduced G S) : FiveAcross G S := by
  intro L R X cov ab out low l r'
  have nonempty {U : Finset V} (n : ¬ Small G S U) : U.Nonempty := by
    by_contra! e
    exact n ⟨fun _ i => (notMem_empty _ (e ▸ i)).elim,fun _ i => (notMem_empty _ (e ▸ i)).elim⟩
  have sub {U W : Finset V} (s : U ⊆ W) (small : Small G S W) : Small G S U :=
    ⟨fun i a j b => small.1 i (s a) j (s b),fun i a => small.2 i (s a)⟩
  have a := nonempty l
  have b := nonempty r'
  by_contra! lt
  have lower := LowCuts.mixed c.crit cov ab out a b low
  obtain ⟨M,N,i,j,eq,d,k,h⟩ := LowCuts.tight c.crit cov ab out a b low (by omega)
  suffices Small G S M ∨ Small G S N from this.elim (fun q => l (sub i q)) (fun q => r' (sub j q))
  rcases h with ⟨mono,_⟩|⟨mono,_⟩
  · obtain ⟨w,t⟩ := mono.choose k eq d
    exact sides c t r
  obtain ⟨w,t⟩ := mono.choose ((crossing_comm ..).trans k) (eq.trans (union_comm ..)) d.symm
  exact (sides c t r).symm

def Bounds (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Prop :=
  potential G S ≤ 5 ∧ (SparseFours G S → potential G S ≤ 2)

/-- Only the capped child needs to preserve sparse contact. -/
def ReducedBalance : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V), Core G S → 5 < S.card → FiveAcross G S → Bounds G S

omit c m [Finite V] in
theorem reduce [Fintype V] (input : ReducedBalance) {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (c : Core G S) (big : 5 < S.card) : Bounds G S := by
  classical
  by_cases r : Reduced G S
  · exact input V G S c big (five_across c r)
  unfold Reduced at r
  push Not at r
  obtain ⟨A,B,z,m,a,b⟩ := r
  have size : S.card = A.card + B.card := by rw [m.cov,card_union_of_disjoint m.dis]
  have lsize : (A ∪ ends G A B).card = A.card + 4 := by
    rw [card_union_of_disjoint (m.dis.mono_right within),four m c.crit]
  have rsize := card_insert_of_notMem m.out
  have l := reduce input (left c m).1 (by omega)
  have k := reduce input (right c m) (by omega)
  unfold Bounds
  rw [balance m c.crit]
  have := k.1
  refine ⟨by have := l.1; omega,fun sp => ?_⟩
  have := l.2 ((left c m).2 sp)
  omega
termination_by S.card
decreasing_by all_goals omega

omit c m [Finite V] in
theorem sufficient (input : ReducedBalance) : CoreBalance := by
  intro V ft eq G adj S h big deg cl sp pair
  have k := (reduce input (G := G) (S := S) ⟨h,deg,cl,pair⟩ big).2 sp
  rw [h.potential_low_high deg] at k
  omega

omit c m [Finite V] in
theorem book_of_reduced (input : ReducedBalance) (k : ℕ) (hk : 9 ≤ k) : Bridge.BKat k :=
  book_of_core (sufficient input) k hk

end ThreeEdges.Cut
