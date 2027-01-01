import ShoreColours

/-! # Two independent savings at a deleted vertex -/
namespace ThreeEdges.Palette
open Finset SimpleGraph BK9 BK9.V3
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A B M S : Finset V} {x : V} {c : V → ℕ} {n : ℕ}

/-- Anticomplete shores can change their colourings independently. -/
theorem two_locks (bad : ¬ ColOn G (insert x S) n) (out : x ∉ S) {c : V → ℕ}
    (a : A ⊆ S)
    (sep : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v) :
    n ≤ (locked G S A n x c).card + (locked G S B n x c).card +
      degIn G (S \ (A ∪ B)) x := by
  classical
  let M := S \ (A ∪ B)
  have sub : range n ⊆ (locked G S A n x c ∪ locked G S B n x c) ∪ (anchors G M x).image c := by
    intro i l
    have lt := mem_range.mp l
    by_contra no
    simp only [mem_union,mem_locked,lt,true_and,not_or] at no
    obtain ⟨⟨ha,hb⟩,hm⟩ := no
    push Not at ha hb
    obtain ⟨d,dc,off,da⟩ := ha
    obtain ⟨e,ec,other,eb⟩ := hb
    have aa : Paint G A n d :=
      ⟨fun _ k => dc.1 _ (a k),fun _ k _ h => dc.2 _ (a k) _ (a h)⟩
    have bb : Paint G (S \ A) n e := ⟨fun _ k => ec.1 _ (mem_sdiff.mp k).1,
      fun _ k _ h => ec.2 _ (mem_sdiff.mp k).1 _ (mem_sdiff.mp h).1⟩
    have f (v) (k : v ∈ S \ A) (g : G.Adj x v) : e v ≠ i := by
      by_cases t : v ∈ B
      · exact eb v t g
      rw [other _ (mem_sdiff.mpr ⟨(mem_sdiff.mp k).1,t⟩)]
      exact fun eq => hm (mem_image.mpr ⟨v,mem_anchors.mpr ⟨mem_sdiff.mpr
        ⟨(mem_sdiff.mp k).1,fun h => (mem_sdiff.mp k).2 ((mem_union.mp h).resolve_right t)⟩,g⟩,eq⟩)
    obtain ⟨⟨u,v⟩,k,t⟩ := clash lt bad (by rw [union_sdiff_of_subset a])
      (by rw [union_sdiff_of_subset a]; exact out) disjoint_sdiff aa bb da f
    obtain ⟨r,s,h⟩ := mem_cutEdges.mp k
    have nv : v ∉ B := fun g => sep _ r _ g h
    have eq := other v (mem_sdiff.mpr ⟨(mem_sdiff.mp s).1,nv⟩)
    exact dc.2 u (a r) v (mem_sdiff.mp s).1 h (t.trans (eq.trans (off v s).symm))
  have le := (card_le_card sub).trans (card_union_le ..)
  rw [card_range] at le
  exact le.trans (Nat.add_le_add (card_union_le ..) card_image_le)

/-- If each shore costs less than d(k-d) edges, both together
require at least k+2 neighbours of the deleted vertex. -/
theorem touch (bad : ¬ ColOn G (insert x S) n) (out : x ∉ S) (p : Paint G S n c)
    (ab : Disjoint A B) (a : A ⊆ S) (b : B ⊆ S)
    (left : crossing G A (S \ A) < degIn G A x * (n - degIn G A x))
    (right : crossing G B (S \ B) < degIn G B x * (n - degIn G B x))
    (sep : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v) : n + 2 ≤ degIn G S x := by
  have low {D : Finset V} (k : D ⊆ S)
      (l : crossing G D (S \ D) < degIn G D x * (n - degIn G D x)) :
      (locked G S D n x c).card < degIn G D x :=
    lt_of_not_ge fun ge => l.not_ge ((Nat.mul_le_mul_right _ ge).trans (locked_product p k))
  have eq := degIn_union (G := G) (disjoint_sdiff (s := A ∪ B) (t := S)) x
  rw [union_sdiff_of_subset (union_subset a b),degIn_union ab] at eq
  have := two_locks (c := c) bad out a sep
  have := low a left
  have := low b right
  omega

#print axioms touch
end ThreeEdges.Palette
