import BoundaryPath

/-! # An odd cycle through the repeated contact -/
namespace ThreeEdges.Boundary
open Function Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest ThreeEdges.Fours ThreeEdges.Bits
open scoped Classical
variable {V T : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D H S L : Finset V} {x y : V} {w : V → ℤ} {a : ℕ} {c : V → Colour}

open ThreeEdges.Cut

/-- One high closes an odd low path. Two adjacent highs close an even
low path, possibly the length-zero path at a common neighbour. -/
def Returns (G : SimpleGraph V) (H D : Finset V) (x i : V) :=
  (∃ j ∈ D, G.Adj j x ∧ Route G D i j (-1)) ∨
  ∃ y ∈ H, G.Adj x y ∧ ∃ j ∈ D, G.Adj j y ∧ Route G D i j 1

theorem sees_of_no_return (d : ConnOn G D) {i : V} (m : i ∈ D) (k : G.Adj i x)
    (no : ¬Returns G H D x i) : Seen G H D x := by
  obtain ⟨w,b,r,path⟩ := rooted d ⟨i,m⟩ i m
  have positive : 0 < weight G D w x := by
    unfold weight
    apply sum_pos'
    · intro j h
      split
      next v =>
        by_contra! u
        have e := path _ h (ne_of_lt u)
        have s : w j = -1 := e.sign.resolve_left (by omega)
        rw [s] at e
        exact no (.inl ⟨j,h,v,e⟩)
      exact le_rfl
    exact ⟨i,m,by simp [k,r]⟩
  refine ⟨⟨w,b,positive.ne'⟩,fun y e _ a => ⟨w,b,?_⟩⟩
  have negative : weight G D w y ≤ 0 := by
    unfold weight
    apply sum_nonpos
    intro j h
    split
    next v =>
      by_contra! u
      have t := path _ h (ne_of_gt u)
      have s : w j = 1 := t.sign.resolve_right (by omega)
      rw [s] at t
      exact no (.inr ⟨y,a,e,j,h,v,t⟩)
    exact le_rfl
  omega

variable [Fintype V]
local notation "Hi" => hi G S
local notation "Lo" => lo G S

theorem odd_contact (m : Core G S) (big : 3 ≤ (Hi).card)
    (tri : ∀ v ∈ Hi, degIn G Hi v = 2) :
    ∃ D, Component G Lo D ∧ (signals G Hi D).card ≤ 3 ∧
      ∃ x ∈ ports G Hi D, ∀ i ∈ D, G.Adj i x → Returns G Hi D x i := by
  obtain ⟨U,d,l,x,j,_,h⟩ := collision m big tri
  refine ⟨U,d,l,x,j,fun i a g => ?_⟩
  by_contra no
  have s := sees_of_no_return d.conn a g no
  rcases h with h|⟨y,t,e,h⟩
  · obtain ⟨w,b,u⟩ := s.1
    exact u (h _ b)
  obtain ⟨k,p⟩ := mem_filter.mp t
  obtain ⟨v,q,r⟩ := degIn_pos_iff.mp p
  obtain ⟨w,b,u⟩ := s.2 y e ⟨v,q,r.symm⟩ k
  exact u (h _ b)

/-- The hypothesis needs only one escaping edge per port, and only
for contacts that are not already single. -/
theorem odd_or_split (crit : CriticalOn G S) (deg : ∀ v ∈ S, degIn G S v ≤ 5)
    (cl : HighClusters G S) (big : 3 ≤ (Hi).card) (tri : ∀ v ∈ Hi, degIn G Hi v = 2)
    (escape : ∀ D, Component G Lo D → ∀ x ∈ ports G Hi D, x ∉ single G Hi D →
      ∃ i ∈ D, G.Adj i x ∧ ¬Returns G Hi D x i) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ¬ConnOn G ((S.erase x).erase y) ∧
      ∃ (F : SimpleGraph V) (A : Finset V) (K : SimpleGraph V) (B : Finset V),
        OreJoin G S F A K B x y ∧ CriticalOn F A ∧ CriticalOn K (insert x B) ∧
        A.card < S.card ∧ (insert x B).card < S.card := by
  apply ore_separation crit deg cl big tri
  intro U d x j
  refine ⟨j,or_iff_not_imp_left.mpr fun n => ?_⟩
  obtain ⟨i,a,g,no⟩ := escape U d x j n
  exact sees_of_no_return d.conn a g no

#print axioms odd_contact
#print axioms odd_or_split
end ThreeEdges.Boundary
