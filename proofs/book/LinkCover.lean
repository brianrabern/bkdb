import LinkBudget

/-! # The same certificate covers every separated pair at every cut -/
namespace ThreeEdges.Boundary.Links
open Function Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest Relation
open ThreeEdges.Support BK9.V3.Partition
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D S : Finset V} {c : V → ℕ} {a b : ℕ}

def Cross (R : Finset V) (c : V → ℕ) (L : V → Bool) (a b : ℕ) (p q : V) :=
  p ∈ R ∧ q ∈ R ∧ L p ≠ L q ∧ (c p = a ∨ c p = b) ∧ (c q = a ∨ c q = b)

/-- Every a-neighbour of the candidate lies across the cut from every
b-neighbour. No ordinary edge of those colours crosses. -/
structure Demand (G : SimpleGraph V) (R : Finset V) (c : V → ℕ)
    (L : V → Bool) (x : V) (a b : ℕ) : Prop where
  left : a < 4
  right : b < 4
  ne : a ≠ b
  split : ∀ y ∈ R, G.Adj x y → c y = a → ∀ z ∈ R, G.Adj x z → c z = b → L y ≠ L z
  absent : ∀ p q, Cross R c L a b p q → ¬ G.Adj p q

variable [Fintype V] [Nonempty V] {P : Policy V} {r s : Sides V} {B : Bool} {K : Holds V}

theorem cover (p : P.BestPaint G r K s B S) (col : FourOn G S c)
    (sub : D ⊆ S) (cap : ∀ z ∈ D, degIn G S z ≤ 4) :
    ∃ t : Finset V → ℕ, (∀ C, Component G D C → t C < 4) ∧
      ∀ x, candidate P G r K s B S D x → ∀ L a b, Demand G (S \ D) c L x a b →
      ∃ C, Component G D C ∧ (t C = a ∨ t C = b) ∧
        ∃ y z, Cross (S \ D) c L a b y z ∧
          touches C (anchors G (S \ D)) y ∧ touches C (anchors G (S \ D)) z := by
  obtain ⟨t,bd,h⟩ := sink_paths p col sub cap
  refine ⟨t,bd,?_⟩
  rintro x ⟨T,reach,m,n,o⟩ L a b d
  obtain ⟨u,v,ends,paths⟩ := h a d.left b d.right d.ne
  obtain ⟨y,yr,g,i,z,zr,k,j,path⟩ := paths T reach m x n o
  by_contra no
  have step (l w) (e : Step G (S \ D) D c t a b u v l w) : L l = L w := by
    by_contra ne
    rcases e with ⟨l',w',adj,q⟩|⟨C,f,r',diff,q⟩
    · exact d.absent l w ⟨l',w',ne,by grind⟩ adj
    obtain ⟨⟨h₁,k₁⟩,h₂,k₂⟩ := (ends C f).resolve_left diff
    obtain ⟨_,_,g₁⟩ := h₁
    obtain ⟨_,_,g₂⟩ := h₂
    exact no ⟨C,f,r',u C,v C,⟨(mem_anchors.mp g₁).1,(mem_anchors.mp g₂).1,
      by grind,k₁,k₂⟩,(ends C f |>.resolve_left diff).1.1,
      (ends C f |>.resolve_left diff).2.1⟩
  have walk (l w) (r' : ReflTransGen (Step G (S \ D) D c t a b u v) l w) : L l = L w := by
    induction r' with
    | refl => rfl
    | tail _ e ih => exact ih.trans (step _ _ e)
  exact d.split y yr g i z zr k j (walk _ _ path)

/-- Even on different cuts or at different positions, two unserved
pairs with a common colour force that colour on a single erased piece. -/
theorem one_centre (p : P.BestPaint G r K s B S) (col : FourOn G S c)
    (sub : D ⊆ S) (cap : ∀ z ∈ D, degIn G S z ≤ 4) (conn : ConnOn G D) :
    ∃ m < 4, ∀ a b d, b ≠ d →
      (∃ x, candidate P G r K s B S D x ∧ ∃ L, Demand G (S \ D) c L x a b) →
      (∃ y, candidate P G r K s B S D y ∧ ∃ M, Demand G (S \ D) c M y a d) → a = m := by
  obtain ⟨t,small,h⟩ := cover p col sub cap
  have eq (C) (f : Component G D C) : C = D := by
    obtain ⟨x,i⟩ := f.nonempty
    exact Subset.antisymm f.sub fun y j => f.contains i (conn x (f.sub i) y j)
  refine ⟨t D % 4,Nat.mod_lt _ (by decide),?_⟩
  rintro a b d ne ⟨x,i,L,l⟩ ⟨y,j,M,r'⟩
  obtain ⟨C,f,u,_⟩ := h x i L a b l
  obtain ⟨E,g,v,_⟩ := h y j M a d r'
  have z := small C f
  rw [eq C f] at u z
  rw [eq E g] at v
  rw [Nat.mod_eq_of_lt z]
  grind

#print axioms one_centre
end ThreeEdges.Boundary.Links
