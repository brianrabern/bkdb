import FourOffers

/-! # Balancing repeated contacts

Each column has at most three entries counting multiplicity. A double
and a single in the same column give an arrow. Along cycles split the
column evenly. The remaining arrows can be ordered strictly downhill.
All weights here are in half-units.
-/
namespace ThreeEdges.Flow
open Finset
open scoped Classical
variable {T V : Type}

private theorem order (r : T → T → Prop) (s : Finset T)
    (sink : ∀ U ⊆ s, U.Nonempty → ∃ i ∈ U, ∀ j ∈ U, ¬r i j) :
    ∃ p : T → ℕ, ∀ i ∈ s, ∀ j ∈ s, r i j → p j < p i := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|h
    · exact ⟨fun _ => 0,by simp⟩
    obtain ⟨x,xs,last⟩ := sink s Subset.rfl h
    obtain ⟨p,k⟩ := ih _ (erase_ssubset xs)
      (fun U sub => sink U (sub.trans (erase_subset ..)))
    refine ⟨fun i => if i = x then 0 else p i + 1,?_⟩
    intro i a j b e
    have n : i ≠ x := by rintro rfl; exact last j b e
    simp only [ite_eq_right n]
    split
    · omega
    next m => exact Nat.succ_lt_succ (k _ (mem_erase.mpr ⟨n,a⟩) _ (mem_erase.mpr ⟨m,b⟩) e)

private theorem cycle (r : T → T → Prop) (U : Finset T) (h : U.Nonempty)
    (next : ∀ i ∈ U, ∃ j ∈ U, r i j) :
    ∃ D : Finset T, D.Nonempty ∧ ∃ f : T → T, (∀ i ∈ D, r i (f i)) ∧ D.image f = D := by
  classical
  let P := fun X : Finset T => X.Nonempty ∧ ∀ i ∈ X, ∃ j ∈ X, r i j
  obtain ⟨D,d,best⟩ := exists_min_image (U.powerset.filter P) card
    ⟨U,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,h,next⟩⟩
  obtain ⟨sub,ne,k⟩ := mem_filter.mp d
  let _ : Nonempty T := ⟨h.choose⟩
  choose! f m e using k
  have inc : D.image f ⊆ D := image_subset_iff.mpr m
  have hd : D.image f ∈ U.powerset.filter P := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (inc.trans (mem_powerset.mp sub)),ne.image _,?_⟩
    exact fun i a => ⟨f i,mem_image_of_mem _ (inc a),e i (inc a)⟩
  exact ⟨D,ne,f,e,eq_of_subset_of_card_le inc (best _ hd)⟩

variable [Fintype T] (m : T → V → ℕ) {x : V} {i j : T}

def Arrow (i j : T) (x : V) := i ≠ j ∧ 2 ≤ m i x ∧ 0 < m j x

def half (i : T) (x : V) := if 0 < m i x then 3 else 0

variable {m}
theorem shape (a : Arrow m i j x) (cap : ∑ u, m u x ≤ 3) :
    m i x = 2 ∧ m j x = 1 ∧ ∀ k, k ≠ i → k ≠ j → m k x = 0 := by
  classical
  obtain ⟨ne,l,r⟩ := a
  have s := (sum_le_sum_of_subset (f := fun u => m u x) (subset_univ {i,j})).trans cap
  rw [sum_pair ne] at s
  refine ⟨by omega,by omega,?_⟩
  intro k p q
  have t := (sum_le_sum_of_subset (f := fun u => m u x) (subset_univ {k,i,j})).trans cap
  rw [sum_insert (by simp [p,q]),sum_pair ne] at t
  omega

theorem unique {k l : T} (a : Arrow m i j x) (b : Arrow m k l x) (cap : ∑ u, m u x ≤ 3) :
    i = k ∧ j = l := by
  obtain ⟨p,q,r⟩ := shape a cap
  obtain ⟨u,v,_⟩ := shape b cap
  have ki : k = i := by
    by_contra n
    have kj : k ≠ j := by rintro rfl; omega
    have := r k n kj
    omega
  subst k
  refine ⟨rfl,?_⟩
  by_contra ne
  have := r l b.1.symm (Ne.symm ne)
  omega

variable (m)
def Balanced (B : Finset V) := ∀ i, ∑ x ∈ B, half m i x = ∑ x ∈ B, 2 * m i x

private theorem around (D : Finset T) (f : T → T) (g : T → V)
    (eq : D.image f = D) (edges : ∀ i ∈ D, Arrow m i (f i) (g i))
    (cap : ∀ i ∈ D, ∑ t, m t (g i) ≤ 3) : Balanced m (D.image g) := by
  classical
  have inj : Set.InjOn g ↑D := by
    intro i h j k e
    have b := edges j k
    rw [← e] at b
    exact (unique (edges i h) b (cap i h)).1
  intro t
  rw [sum_image inj,sum_image inj]
  let δ := fun i => if i = t then 1 else 0
  have same : ∑ i ∈ D, δ (f i) = ∑ i ∈ D, δ i := by
    have j : Set.InjOn f ↑D := card_image_iff.mp (by rw [eq])
    rw [← sum_image j,eq]
  have step (i) (h : i ∈ D) :
      half m t (g i) + δ i = 2 * m t (g i) + δ (f i) := by
    have a := edges i h
    obtain ⟨u,v,r⟩ := shape a (cap i h)
    unfold half δ
    by_cases e : i = t
    · subst t; simp [u,a.1.symm]
    by_cases k : f i = t
    · subst t; simp [v,a.1]
    simp [e,k,r t (Ne.symm e) (Ne.symm k)]
  have s := sum_congr (s₁ := D) rfl step
  rw [sum_add_distrib,sum_add_distrib,same] at s
  exact Nat.add_right_cancel s

theorem split (H : Finset V) (cap : ∀ x ∈ H, ∑ i, m i x ≤ 3) :
    ∃ B ⊆ H, Balanced m B ∧ (∀ x ∈ B, ∃ i j, Arrow m i j x) ∧
      ∃ p : T → ℕ, ∀ x ∈ H, x ∉ B → ∀ i j, Arrow m i j x → p j < p i := by
  classical
  let P := fun B : Finset V => Balanced m B ∧ ∀ x ∈ B, ∃ i j, Arrow m i j x
  obtain ⟨B,b,best⟩ := exists_max_image (H.powerset.filter P) card
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [Balanced],by simp⟩⟩
  obtain ⟨sub,bal,ok⟩ := mem_filter.mp b
  have bh := mem_powerset.mp sub
  refine ⟨B,bh,bal,ok,?_⟩
  let r := fun i j => ∃ x ∈ H, x ∉ B ∧ Arrow m i j x
  suffices ∃ p : T → ℕ, ∀ i ∈ univ, ∀ j ∈ univ, r i j → p j < p i by
    obtain ⟨p,h⟩ := this
    exact ⟨p,fun x a n i j e => h i (mem_univ _) j (mem_univ _) ⟨x,a,n,e⟩⟩
  apply order
  intro U _ ne
  by_contra! stuck
  obtain ⟨D,pos,f,k,eq⟩ := cycle r U ne stuck
  obtain ⟨i,u⟩ := pos
  have : Nonempty V := ⟨(k i u).choose⟩
  unfold r at k
  choose! g gh out a using k
  have add := around m D f g eq a (fun t h => cap _ (gh t h))
  have dis : Disjoint B (D.image g) := by
    apply disjoint_left.mpr
    intro x h t
    obtain ⟨j,v,rfl⟩ := mem_image.mp t
    exact out j v h
  have more : B ∪ D.image g ∈ H.powerset.filter P := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset bh (image_subset_iff.mpr gh)),?_,?_⟩
    · intro t
      rw [sum_union dis,sum_union dis,bal t,add t]
    intro x h
    rcases mem_union.mp h with m|m
    · exact ok x m
    obtain ⟨j,v,rfl⟩ := mem_image.mp m
    exact ⟨_,_,a j v⟩
  have cmp := best _ more
  rw [card_union_of_disjoint dis] at cmp
  have := card_pos.mpr (show (D.image g).Nonempty from ⟨_,mem_image_of_mem _ u⟩)
  omega

end ThreeEdges.Flow
