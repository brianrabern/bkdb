import SinkLinks

/-! # Complementary pairs spend disjoint sets of components -/
namespace ThreeEdges.Boundary.Links
open Function Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static Relation
open ThreeEdges.Support BK9.V3.Partition
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D S : Finset V} {c : V → ℕ} {a b d e : ℕ}
    {I J : Type} [Fintype I] [Fintype J]

/-- Each input is a choice of bits on the ordinary Kempe components.
Two different inputs must differ by a switch freeing a colour at some
candidate (possibly a different candidate for each comparison). -/
structure Tests (G : SimpleGraph V) (R : Finset V) (c : V → ℕ) (X : V → Prop)
    (a b : ℕ) (F : (I → Bool) → V → Bool) : Prop where
  real : ∀ i, ∀ x ∈ R, ∀ y ∈ R, G.Adj x y →
    ((c x = a ∧ c y = b) ∨ (c x = b ∧ c y = a)) → F i x = F i y
  detect : ∀ i j, i ≠ j → ∃ x, X x ∧
    ∀ y ∈ R, G.Adj x y → c y = a → ∀ z ∈ R, G.Adj x z → c z = b →
      (F i y = F j y ↔ F i z ≠ F j z)

noncomputable def pieces (G : SimpleGraph V) (D : Finset V) :=
  D.powerset.filter (Component G D)

noncomputable def active (G : SimpleGraph V) (D : Finset V) (t : Finset V → ℕ) (a b : ℕ) :=
  (pieces G D).filter fun C => t C = a ∨ t C = b

variable {X : V → Prop} {F : (I → Bool) → V → Bool} {H : (J → Bool) → V → Bool}

private theorem parity (a b c d : Bool) (h : a = b ↔ c = d) : a = c ↔ b = d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

omit [DecidableRel G.Adj] in
theorem Tests.bound {t : Finset V → ℕ} {u v : Finset V → V} (h : Tests G S c X a b F)
    (paths : ∀ x, X x → ∃ y ∈ S, G.Adj x y ∧ c y = a ∧ ∃ z ∈ S, G.Adj x z ∧ c z = b ∧
      ReflTransGen (Step G S D c t a b u v) y z) :
    Fintype.card I ≤ (active G D t a b).card := by
  let W := active G D t a b
  let code (i : I → Bool) (C : ↥W) := decide (F i (u C) = F i (v C))
  have inj : Injective code := by
    intro i j eq
    by_contra ne
    obtain ⟨x,hx,split⟩ := h.detect i j ne
    obtain ⟨y,m,g,k,z,n,l,r,path⟩ := paths x hx
    let A w := F i w = F j w
    have step (p q) (s : Step G S D c t a b u v p q) : A p ↔ A q := by
      rcases s with ⟨p',q',e,o⟩|⟨C,f,b',_,o⟩
      · unfold A
        rw [h.real i p p' q q' e o,h.real j p p' q q' e o]
      have w : C ∈ W := mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_powerset.mpr f.sub,f⟩,b'⟩
      have bit : (F i (u C) = F i (v C) ↔ F j (u C) = F j (v C)) := by
        simpa [code] using congrFun eq ⟨C,w⟩
      unfold A
      rcases o with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact parity _ _ _ _ bit
      exact (parity _ _ _ _ bit).symm
    have walk (p q) (w : ReflTransGen (Step G S D c t a b u v) p q) : A p ↔ A q := by
      induction w with
      | refl => exact Iff.rfl
      | tail _ e ih => exact ih.trans (step _ _ e)
    have same : F i y = F j y ↔ F i z = F j z := walk _ _ path
    have diff := split y m g k z n l r
    tauto
  have le := Fintype.card_le_of_injective code inj
  simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe] at le
  by_contra! n
  exact (not_lt_of_ge le) (Nat.pow_lt_pow_right (by decide) n)

variable [Fintype V] [Nonempty V] {P : Policy V} {r s : Sides V} {B : Bool} {K : Holds V}

def candidate (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj] (r : Sides V) (K : Holds V)
    (s : Sides V) (B : Bool) (S D : Finset V) (x : V) :=
  ∃ T, ReflTransGen (P.Move G r K B) s T ∧ S ⊆ T B ∧ x ∈ T B \ S ∧ ∀ z ∈ D, ¬G.Adj x z

theorem complementary (p : P.BestPaint G r K s B S) (col : FourOn G S c)
    (sub : D ⊆ S) (cap : ∀ z ∈ D, degIn G S z ≤ 4)
    (i : a < 4) (j : b < 4) (k : d < 4) (l : e < 4) (ab : a ≠ b) (de : d ≠ e)
    (apart : ∀ m, m = a ∨ m = b → ¬ (m = d ∨ m = e))
    (f : Tests G (S \ D) c (candidate P G r K s B S D) a b F)
    (h : Tests G (S \ D) c (candidate P G r K s B S D) d e H) :
    Fintype.card I + Fintype.card J ≤ (pieces G D).card := by
  obtain ⟨t,_,paths⟩ := sink_paths p col sub cap
  obtain ⟨u,v,_,first⟩ := paths a i b j ab
  obtain ⟨w,z,_,second⟩ := paths d k e l de
  have left := f.bound (D := D) (t := t) (u := u) (v := v) (by
    rintro x ⟨T,r',m,n,o⟩; exact first T r' m x n o)
  have right := h.bound (D := D) (t := t) (u := w) (v := z) (by
    rintro x ⟨T,r',m,n,o⟩; exact second T r' m x n o)
  apply le_trans (Nat.add_le_add left right)
  have dis : Disjoint (active G D t a b) (active G D t d e) :=
    Finset.disjoint_left.mpr fun _ m n => apart _ (mem_filter.mp m).2 (mem_filter.mp n).2
  rw [← card_union_of_disjoint dis]
  exact card_le_card (union_subset (filter_subset ..) (filter_subset ..))

#print axioms complementary

end ThreeEdges.Boundary.Links
