import Layer
import Mathlib.Logic.Relation

/-! Exact width for a given order when port permutations can be mixed
cycle by cycle. A slide fills one blank while erasing one row. -/
namespace Reopen
open Finset Relation Function
open scoped Classical

structure Plan (W Q : Type) where
  B : Net W Q
  old : W → C
  new : W → C
  initial : Finset W
  p : Witness Q
  r : Witness Q
  before : ∀ q, Injective (p q)
  after : Good B new r
  start : ∀ q s, B q s ∉ initial → old (B q s) ≠ p q s.1

namespace Plan
variable {W Q : Type} (P : Plan W Q)

/-- Following this cycle forces all its ports to switch together. -/
abbrev Cycle (q : Q) := ReflTransGen (fun i j => P.r q i = P.p q j)

def Arc (x y : W) :=
  ∃ q s t, P.B q s = x ∧ P.new x = P.p q s.1 ∧ P.Cycle q s.1 t.1 ∧
    P.B q t = y ∧ P.old y = P.r q t.1

/-- F has been placed in its final colors. E is blank. -/
def Valid (F E : Finset W) :=
  Disjoint F E ∧ (∀ v ∈ P.initial, v ∉ F → v ∈ E) ∧
  ∃ π : Witness Q, (∀ q, Injective (π q)) ∧
    (∀ q i, π q i = P.r q i ∨ π q i = P.p q i) ∧
    (∀ q s, P.B q s ∈ F → P.new (P.B q s) ≠ π q s.1) ∧
    (∀ q s, P.B q s ∉ F → P.B q s ∉ E → P.old (P.B q s) ≠ π q s.1)

variable [Fintype W]
noncomputable def front (F : Finset W) : Finset W :=
  univ.filter fun y => y ∉ F ∧ (y ∈ P.initial ∨ ∃ x ∈ F, P.Arc x y)

theorem exactFront (F E : Finset W) :
    P.Valid F E ↔ Disjoint F E ∧ P.front F ⊆ E := by
  constructor
  · rintro ⟨dis,inc,π,d,hy,a,b⟩
    refine ⟨dis,?_⟩
    intro y m
    obtain ⟨n,h⟩ := (mem_filter.mp m).2
    rcases h with i|⟨x,mx,q,s,t,rfl,e,path,rfl,g⟩
    · exact inc y i n
    have go : π q s.1 = P.r q s.1 := (hy q _).resolve_right (fun h => a q s mx (e.trans h.symm))
    have walk (j) (p : P.Cycle q s.1 j) : π q j = P.r q j := by
      induction p with
      | refl => exact go
      | @tail i j _ edge ih =>
        rcases hy q j with v|v
        · exact v
        have eq := d q (ih.trans (edge.trans v.symm))
        rwa [← eq]
    by_contra no
    exact b q t n no (g.trans (walk _ path).symm)
  rintro ⟨dis,inc⟩
  let T := fun q j => ∃ s, P.B q s ∈ F ∧ P.new (P.B q s) = P.p q s.1 ∧ P.Cycle q s.1 j
  let π := fun q i => if T q i then P.r q i else P.p q i
  have next (q i j) (m : T q i) (e : P.r q i = P.p q j) : T q j := by
    obtain ⟨s,v,h,p⟩ := m
    exact ⟨s,v,h,p.tail e⟩
  refine ⟨dis,fun v m n => inc (mem_filter.mpr ⟨mem_univ _,n,.inl m⟩),π,?_,?_,?_,?_⟩
  · intro q i j e
    unfold π at e
    split_ifs at e with a b b
    · exact P.after.1 q e
    · exact (b (next q i j a e)).elim
    · exact (a (next q j i b e.symm)).elim
    exact P.before q e
  · intro q i
    unfold π; split <;> simp
  · intro q s m e
    unfold π at e
    split at e
    · exact P.after.2 q s e
    next no => exact no ⟨s,m,e,.refl⟩
  intro q t n out e
  apply out
  apply inc
  refine mem_filter.mpr ⟨mem_univ _,n,?_⟩
  unfold π at e
  split at e
  · next m =>
      obtain ⟨s,h,a,p⟩ := m
      exact .inr ⟨_,h,q,s,t,rfl,a,p,rfl,e⟩
  exact .inl (Classical.byContradiction fun no => P.start q t no e)

inductive Reach (k : ℕ) : Finset W → Finset W → Prop where
  | start (ok : P.Valid ∅ P.initial) (le : P.initial.card ≤ k) : Reach k ∅ P.initial
  | erase {F E} (pre : Reach k F E) (y) (new : y ∉ E)
      (ok : P.Valid F (insert y E)) (le : (insert y E).card ≤ k) :
      Reach k F (insert y E)
  | write {F E} (pre : Reach k F E) (v) (n : v ∉ F)
      (ok : P.Valid (insert v F) (E.erase v)) (le : (E.erase v).card ≤ k) :
      Reach k (insert v F) (E.erase v)
  | slide {F E} (pre : Reach k F E) (v y) (n : v ∉ F) (old : v ∈ E) (new : y ∉ E)
      (ok : P.Valid (insert v F) (insert y (E.erase v))) (le : (insert y (E.erase v)).card ≤ k) :
      Reach k (insert v F) (insert y (E.erase v))

variable {P} {F E G : Finset W} {k : ℕ}

omit [Fintype W] in
theorem Reach.live (p : P.Reach k F E) : P.Valid F E ∧ E.card ≤ k := by
  cases p <;> exact ⟨by assumption,by assumption⟩

theorem Reach.advance {E : Finset W} (v : W) (n : v ∉ F) (p : P.Reach k F E)
    (sub : E.erase v ⊆ G) (ok : P.Valid (insert v F) G) (le : G.card ≤ k) :
    P.Reach k (insert v F) G := by
  by_cases back : G ⊆ E.erase v
  · have e := Subset.antisymm back sub
    rw [e] at ok le ⊢
    exact .write p v n ok le
  obtain ⟨y,my,out⟩ := not_subset.mp back
  have yv : y ≠ v := by rintro rfl; exact disjoint_left.mp ok.1 (mem_insert_self _ _) my
  have fresh : y ∉ E := fun m => out (mem_erase.mpr ⟨yv,m⟩)
  have sub' : (insert y E).erase v ⊆ G := by
    intro x m
    obtain ⟨ne,xm⟩ := mem_erase.mp m
    rcases mem_insert.mp xm with rfl|h
    · exact my
    exact sub (mem_erase.mpr ⟨ne,h⟩)
  by_cases room : E.card < k
  · have small := (card_insert_le y E).trans room
    have live : P.Valid F (insert y E) := by
      apply (P.exactFront _ _).mpr
      refine ⟨disjoint_left.mpr ?_,((P.exactFront _ _).mp p.live.1).2.trans (subset_insert _ _)⟩
      intro x m t
      rcases mem_insert.mp t with rfl|h
      · exact disjoint_left.mp ok.1 (mem_insert_of_mem m) my
      exact disjoint_left.mp p.live.1.1 m h
    exact Reach.advance v n (.erase p y fresh live small) sub' ok le
  have m : v ∈ E := by
    by_contra no
    rw [erase_eq_of_notMem (show v ∉ insert y E by simp [Ne.symm yv,no])] at sub'
    have := (card_le_card sub').trans le
    rw [card_insert_of_notMem fresh] at this
    omega
  have inc := insert_subset my sub
  have eq := eq_of_subset_of_card_le inc (by
    rw [card_insert_of_notMem out,card_erase_of_mem m]; omega)
  rw [← eq] at ok le ⊢
  exact .slide p v y n m fresh ok le
termination_by k - E.card
decreasing_by rw [card_insert_of_notMem fresh]; omega

/-- A certificate is just an order whose cuts are small. -/
inductive Order (P : Plan W Q) (k : ℕ) : Finset W → Prop where
  | empty (le : P.initial.card ≤ k) : Order P k ∅
  | add {F : Finset W} (pre : Order P k F) (v) (n : v ∉ F) (le : (P.front (insert v F)).card ≤ k) :
      Order P k (insert v F)

theorem realize (p : P.Order k F) : P.Reach k F (P.front F) := by
  induction p with
  | empty le =>
    have eq : P.front ∅ = P.initial := by ext; simp [front]
    rw [eq]
    exact .start ((P.exactFront _ _).mpr ⟨by simp,eq.subset⟩) le
  | @add A pre v n le ih =>
    apply Reach.advance v n ih _ _ le
    · intro y my
      obtain ⟨yv,m⟩ := mem_erase.mp my
      obtain ⟨no,s⟩ := (mem_filter.mp m).2
      refine mem_filter.mpr ⟨mem_univ _,by simp [yv,no],?_⟩
      rcases s with h|⟨x,mx,e⟩
      · exact .inl h
      exact .inr ⟨x,mem_insert_of_mem mx,e⟩
    exact (P.exactFront _ _).mpr ⟨disjoint_left.mpr (fun _ m h =>
      (mem_filter.mp h).2.1 m),Subset.rfl⟩

theorem optimal (P : Plan W Q) (k : ℕ) :
    P.Reach k univ ∅ ↔ P.Order k univ := by
  have necessity {A D} (p : P.Reach k A D) : P.Order k A := by
    induction p with
    | start _ le => exact .empty le
    | erase _ _ _ _ _ ih => exact ih
    | write _ v n ok le ih | slide _ v _ n _ _ ok le ih =>
      exact .add ih v n ((card_le_card ((P.exactFront _ _).mp ok).2).trans le)
  exact ⟨necessity,fun p => by simpa [front] using realize p⟩
end Plan
end Reopen
