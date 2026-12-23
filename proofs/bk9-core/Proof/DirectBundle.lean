import DirectBatches

/-! # XIV §2. The clique test with up to four prescriptions. -/
namespace BK9.V3.Direct
open Finset Reverse MuleLists MuleLemmas Tips
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {R K X Y : Finset V} {U W : Finset (Finset V)} {j : Bool}

def Free (G : SimpleGraph V) (R : Finset V) (U : Finset (Finset V))
    (c : V → ℕ) (d : Finset V → ℕ) :=
  ∀ X ∈ U, d X < 8 ∧ ∀ x ∈ X, ∀ r ∈ R, G.Adj x r → d X ≠ c r

def Writes (R T : Finset V) (U : Finset (Finset V)) (c : V → ℕ) (d : Finset V → ℕ) :=
  ∀ x ∈ T, x ∉ R → ∃ X ∈ U, x ∈ X ∧ c x = d X

def FitsFive (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V)
    (U : Finset (Finset V)) := ∀ X ∈ U, ∀ x ∈ X, degIn G R x ≤ 5

def Secure (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V)
    (W : Finset (Finset V)) (j : Bool) :=
  j = true → ∀ K, G.IsNClique 6 K → (∀ X ∈ W, K ⊆ nb G R X) → False

def Both (G H : SimpleGraph V) (R : Finset V) (U W : Finset (Finset V)) (j : Bool) : Prop :=
  ∃ c d, Good H c R ∧ Free G R U c d ∧
    (∀ T g, (∀ x ∈ R, g x = c x) → Writes R T U g d → Free G T W g d) ∧
    (j = true → ∀ X ∈ W, ∀ Y ∈ W, X ≠ Y → d X ≠ d Y)

omit [DecidableRel G.Adj] [Fintype V] in
theorem Requests.both {H : SimpleGraph V} (ab : Disjoint U W)
    (h : Requests G H (links G U W j) id R (U ∪ W)) : Both G H R U W j := by
  obtain ⟨c,d,g,b,free⟩ := h
  refine ⟨c,d,g,fun X i => ⟨b.1 _ (mem_union_left _ i),free _ (mem_union_left _ i)⟩,?_,?_⟩
  · intro T f old write Y i
    refine ⟨b.1 _ (mem_union_right _ i),?_⟩
    intro y k x h e
    by_cases r : x ∈ R
    · rw [old _ r]
      exact free Y (mem_union_right _ i) _ k _ r e
    obtain ⟨X,l,p,a⟩ := write x h r
    rw [a]
    exact b.2 _ (mem_union_right _ i) _ (mem_union_left _ l)
      ⟨fun e => disjoint_left.mp ab l (e ▸ i),.inr ⟨.inr ⟨i,l⟩,y,k,x,p,e⟩⟩
  · intro hj X i Y k n
    exact b.2 _ (mem_union_right _ i) _ (mem_union_right _ k) ⟨n,.inl ⟨i,k,hj⟩⟩

theorem Batch.colour (m : Minimum G) (l : Batch U) (r : Batch W)
    (d : Disjoint (rows U) (rows W)) (dr : Disjoint R (rows U)) (ds : Disjoint R (rows W))
    (lc : ∀ X ∈ U, (nb G (R ∪ rows W) X).card ≤ 9)
    (rc : ∀ X ∈ W, (nb G (R ∪ rows U) X).card + j.toNat ≤ 9)
    (left : FitsFive G R U) (right : FitsFive G R W) (safe : Secure G R W j) :
    Both G G R U W j := by
  classical
  have ab := l.separate d
  have size (X) (i : X ∈ U ∪ W) : X.card = 2 := (mem_union.mp i).elim (l.two X) (r.two X)
  apply Requests.both ab
  refine plain m (l.apart_union r d) (fun _ i => (mem_union.mp i).elim
    (fun h => dr.mono_right (inside h)) (fun h => ds.mono_right (inside h))) size
    (l.pos.mono subset_union_left) (l.budget r d dr ds lc rc) ?_
  intro K _ L lle n cl links' cover
  rcases L.eq_empty_or_nonempty with rfl|⟨X,i⟩
  · rw [card_empty,add_zero] at n
    exact no_K9 m.childMinimal n cl
  have first : (L ∩ U).card ≤ 1 := by
    apply card_le_one.mpr
    intro x a y b
    obtain ⟨p,h⟩ := mem_inter.mp a
    obtain ⟨q,k⟩ := mem_inter.mp b
    by_contra ne
    have xo := disjoint_left.mp ab h
    have yo := disjoint_left.mp ab k
    rcases (links' _ p _ q ne).2 with t|⟨t,_⟩
    · exact xo t.1
    exact t.elim (fun u => yo u.2) (fun u => xo u.1)
  have ll : L ⊆ (L ∩ U) ∪ (L ∩ W) := fun _ i =>
    mem_union.mpr ((mem_union.mp (lle i)).imp
      (fun h => mem_inter.mpr ⟨i,h⟩) (fun h => mem_inter.mpr ⟨i,h⟩))
  have le := (card_le_card ll).trans (card_union_le ..)
  have bound := (card_le_card (inter_subset_right (s₁ := L) (s₂ := W))).trans r.cap
  by_cases k : 7 ≤ K.card
  · have cap : ∀ x ∈ X, degIn G R x ≤ 5 := (mem_union.mp (lle i)).elim (left X) (right X)
    obtain ⟨a,b,_,e⟩ := card_eq_two.mp (size _ (lle i))
    subst X
    exact no_seven_cover m (cap a (by simp)) (cap b (by simp)) (cover _ i) k cl
  have full : L ∩ W = W := eq_of_subset_of_card_le inter_subset_right (by have := r.cap; omega)
  obtain ⟨A,h,B,h',ne⟩ := one_lt_card.mp (show 1 < (L ∩ W).card by omega)
  obtain ⟨ai,aw⟩ := mem_inter.mp h
  obtain ⟨bi,bw⟩ := mem_inter.mp h'
  have on : j = true := by
    rcases (links' _ ai _ bi ne).2 with t|⟨t,_⟩
    · exact t.2.2
    exact (t.elim (fun u => disjoint_right.mp ab aw u.1) (fun u => disjoint_right.mp ab bw u.2)).elim
  exact safe on K ⟨fun _ i _ j => cl _ i _ j,by omega⟩ (fun _ h =>
    cover _ (mem_inter.mp (show _ ∈ L ∩ W by rw [full]; exact h)).1)

end BK9.V3.Direct
