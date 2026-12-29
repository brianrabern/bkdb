import CriticalCut

/-! # Every available colour pair has a crossing edge -/
namespace ThreeEdges.Palette
open Finset SimpleGraph BK9 BK9.V3
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A B S : Finset V} {x : V} {c d : V → ℕ} {n : ℕ}

def Paint (G : SimpleGraph V) (A : Finset V) (k : ℕ) (c : V → ℕ) :=
  (∀ v ∈ A, c v < k) ∧ ∀ v ∈ A, ∀ w ∈ A, G.Adj v w → c v ≠ c w

def available (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (k : ℕ) (x : V) (c : V → ℕ) := range k \ (anchors G A x).image c

omit [DecidableEq V] in
theorem slots : n ≤ (available G A n x c).card + degIn G A x := by
  have h := le_card_sdiff ((anchors G A x).image c) (range n)
  rw [card_range] at h
  have a : ((anchors G A x).image c).card ≤ degIn G A x := card_image_le
  unfold available
  omega

private def rotate (n a t u : ℕ) :=
  if u = a then n else (Equiv.swap a n u + t) % n

private theorem base_lt {u a : ℕ} (ha : a < n + 1) (hu : u < n + 1) (ne : u ≠ a) :
    Equiv.swap a n u < n := by
  simp only [Equiv.swap_apply_def]
  split_ifs <;> omega

private theorem rot_inj {a t u v : ℕ} (pos : 0 < n) (ha : a < n+1)
    (hu : u < n+1) (hv : v < n+1) (eq : rotate n a t u = rotate n a t v) : u = v := by
  unfold rotate at eq
  split_ifs at eq with e f g
  · exact e.trans f.symm
  · exact ((Nat.mod_lt _ pos).ne eq.symm).elim
  · exact ((Nat.mod_lt _ pos).ne eq).elim
  exact (Equiv.swap a n).injective ((Nat.ModEq.add_right_cancel
    (Nat.ModEq.refl t) eq).eq_of_lt_of_lt (base_lt ha hu e) (base_lt ha hv g))

omit [DecidableEq V] in
private theorem aligned {a t : ℕ} (pos : 0 < n) (pc : Paint G A (n+1) c)
    (ha : a ∈ available G A (n+1) x c) :
    Paint G A (n+1) (rotate n a t ∘ c) ∧
    ∀ i ∈ A, G.Adj x i → rotate n a t (c i) ≠ n := by
  have ab := mem_range.mp (mem_sdiff.mp ha).1
  refine ⟨⟨?_,fun i hi j hj e eq => pc.2 _ hi _ hj e
    (rot_inj pos ab (pc.1 _ hi) (pc.1 _ hj) eq)⟩,?_⟩
  · intro i _
    simp only [Function.comp_apply,rotate]
    split
    · omega
    exact (Nat.mod_lt _ pos).trans (Nat.lt_succ_self _)
  intro i hi e
  have ne : c i ≠ a := fun k =>
    (mem_sdiff.mp ha).2 (mem_image.mpr ⟨i,mem_anchors.mpr ⟨hi,e⟩,k⟩)
  unfold rotate
  rw [ite_eq_right ne]
  exact (Nat.mod_lt _ pos).ne

theorem clash {k : ℕ} (pin : n < k) (bad : ¬ ColOn G S k) (cov : S = insert x (A ∪ B))
    (out : x ∉ A ∪ B) (dis : Disjoint A B)
    (pc : Paint G A k c) (pd : Paint G B k d)
    (ac : ∀ i ∈ A, G.Adj x i → c i ≠ n)
    (bd : ∀ i ∈ B, G.Adj x i → d i ≠ n) :
    ∃ e ∈ cutEdges G A B, c e.1 = d e.2 := by
  classical
  by_contra! no
  let f (i) := if i ∈ A then c i else d i
  have fa (i) (h : i ∈ A) : f i = c i := ite_eq_left h
  have fb (i) (h : i ∈ B) : f i = d i := ite_eq_right (disjoint_right.mp dis h)
  have off (i) (h : i ∈ A ∪ B) (e : G.Adj x i) : f i ≠ n := by
    rcases mem_union.mp h with k|k
    · rw [fa i k]; exact ac _ k e
    rw [fb i k]; exact bd _ k e
  apply bad
  rw [cov]
  refine ⟨fun i => if i = x then n else f i,?_,?_⟩
  · intro i hi
    dsimp only
    split
    · omega
    next ne =>
      rcases mem_union.mp ((mem_insert.mp hi).resolve_left ne) with k|k
      · rw [fa i k]; exact pc.1 _ k
      rw [fb i k]; exact pd.1 _ k
  intro i hi j hj e
  dsimp only
  have other (v) (h : v ∈ A ∪ B) : v ≠ x := fun k => out (k ▸ h)
  rcases mem_insert.mp hi with rfl|u
  · simpa [e.ne.symm] using (off j ((mem_insert.mp hj).resolve_left e.ne.symm) e).symm
  rw [ite_eq_right (other _ u)]
  rcases mem_insert.mp hj with rfl|v
  · simpa using off i u e.symm
  rw [ite_eq_right (other _ v)]
  rcases mem_union.mp u with l|l <;> rcases mem_union.mp v with r|r
  · rw [fa i l,fa j r]; exact pc.2 _ l _ r e
  · rw [fa i l,fb j r]; exact no (i,j) (mem_cutEdges.mpr ⟨l,r,e⟩)
  · rw [fb i l,fa j r]; exact (no (j,i) (mem_cutEdges.mpr ⟨r,l,e.symm⟩)).symm
  rw [fb i l,fb j r]; exact pd.2 _ l _ r e


variable (bad : ¬ ColOn G S (n+1)) (cov : S = insert x (A ∪ B))
    (out : x ∉ A ∪ B) (dis : Disjoint A B)
    (pc : Paint G A (n+1) c) (pd : Paint G B (n+1) d)
    (few : crossing G A B < n)
include bad cov out dis pc pd few

/-- Prescribe the colour of x on each shore. Rotate the other n colours.
A crossing edge can obstruct at most one rotation unless both its
ends carry the prescribed colours. -/
theorem rectangle :
    available G A (n+1) x c ×ˢ available G B (n+1) x d ⊆
      (cutEdges G A B).image (fun e => (c e.1,d e.2)) := by
  classical
  rintro ⟨a,b⟩ h
  obtain ⟨ha,hb⟩ := mem_product.mp h
  have pos : 0 < n := Nat.zero_lt_of_lt few
  have rot (t : ℕ) : ∃ e ∈ cutEdges G A B,
      rotate n a t (c e.1) = rotate n b 0 (d e.2) := by
    obtain ⟨pa,xa⟩ := aligned (t := t) pos pc ha
    obtain ⟨pb,xb⟩ := aligned (t := 0) pos pd hb
    exact clash (Nat.lt_succ_self _) bad cov out dis pa pb xa xb
  choose f edge block using rot
  by_contra no
  have inj : Set.InjOn f ↑(range n) := by
    intro i hi j hj eq
    have k := block j
    rw [← eq] at k
    have ne : c (f i).1 ≠ a := by
      intro l
      have t := block i
      rw [rotate,ite_eq_left l,rotate] at t
      split at t
      next r => exact no (mem_image.mpr ⟨_,edge i,Prod.ext l r⟩)
      exact (Nat.mod_lt _ pos).ne t.symm
    have u := (block i).trans k.symm
    simp only [rotate,ne,↓reduceIte] at u
    exact (Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) u).eq_of_lt_of_lt
      (mem_range.mp hi) (mem_range.mp hj)
  have le := card_le_card_of_injOn (s := range n) (t := cutEdges G A B)
    f (fun i _ => edge i) inj
  rw [card_range,card_cutEdges] at le
  exact few.not_ge le

theorem product_bound :
    (available G A (n+1) x c).card * (available G B (n+1) x d).card ≤ crossing G A B := by
  have le := (card_le_card (rectangle bad cov out dis pc pd few)).trans card_image_le
  rwa [card_product, card_cutEdges] at le

/-- In the equality case every crossing edge has both colours available.
In particular neither endpoint can see x. -/
theorem exact_rectangle
    (eq : crossing G A B ≤ (available G A (n+1) x c).card * (available G B (n+1) x d).card) :
    available G A (n+1) x c ×ˢ available G B (n+1) x d =
      (cutEdges G A B).image (fun e => (c e.1,d e.2)) := by
  apply eq_of_subset_of_card_le (rectangle bad cov out dis pc pd few)
  rw [card_product]
  exact card_image_le.trans ((card_cutEdges ..).le.trans eq)

#print axioms rectangle
end ThreeEdges.Palette
