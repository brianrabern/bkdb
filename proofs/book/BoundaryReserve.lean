import BoundaryPinned

/-! # Reserve one free arrival per class before choosing any colours -/
namespace ThreeEdges.Boundary
open Function Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest ThreeEdges.Fours ThreeEdges.Bits
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D S L P Q R : Finset V} {x y z : V}
local notation "Hh" => hi G S
local notation "Ll" => lo G S

variable {A B U T H : Finset V} {v : V} {w : V → ℤ}
    {c d f : V → ℕ} {a b : ℕ}

namespace ReturnTree
variable {C B : Finset (Finset V)}

open Projection ThreeEdges.Cut
variable {I J W : Finset V}

/-- To preserve the ability to omit any one noncompulsory vertex, four
vertices suffice. Take two disjoint edges, or keep one edge and one
alternative for each of its ends. -/
theorem four_support (E : V → V → Prop) (has : ∃ x y, E x y)
    (avoid : ∀ z ∉ I, ∃ x y, E x y ∧ x ≠ z ∧ y ≠ z) :
    ∃ U : Finset V, U.card ≤ 4 ∧ (∃ x ∈ U, ∃ y ∈ U, E x y) ∧
      ∀ z ∉ I, ∃ x ∈ U, ∃ y ∈ U, E x y ∧ x ≠ z ∧ y ≠ z := by
  obtain ⟨x,y,e⟩ := has
  have size (a b : V) : ({x,y,a,b} : Finset V).card ≤ 4 :=
    (card_insert_le ..).trans (Nat.succ_le_succ ((card_insert_le ..).trans
      (Nat.succ_le_succ ((card_insert_le ..).trans (by simp)))))
  by_cases dis : ∃ a b, E a b ∧ a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y
  · obtain ⟨a,b,f,h⟩ := dis
    refine ⟨_,size a b,⟨x,by simp,y,by simp,e⟩,fun z _ => ?_⟩
    by_cases n : x ≠ z ∧ y ≠ z
    · exact ⟨x,by simp,y,by simp,e,n⟩
    exact ⟨a,by simp,b,by simp,f,by grind⟩
  have alt (z : V) : ∃ a, z ∉ I → ∃ u v, E u v ∧ u ≠ z ∧ v ≠ z ∧
      (u = x ∨ u = y ∨ u = a) ∧ (v = x ∨ v = y ∨ v = a) := by
    by_cases m : z ∈ I
    · exact ⟨x,fun n => (n m).elim⟩
    obtain ⟨u,v,h,n,k⟩ := avoid z m
    by_cases l : u = x ∨ u = y
    · exact ⟨v,fun _ => ⟨u,v,h,n,k,l.imp_right Or.inl,Or.inr (Or.inr rfl)⟩⟩
    exact ⟨u,fun _ => ⟨u,v,h,n,k,Or.inr (Or.inr rfl),by grind⟩⟩
  obtain ⟨a,l⟩ := alt x
  obtain ⟨b,r⟩ := alt y
  refine ⟨_,size a b,⟨x,by simp,y,by simp,e⟩,fun z k => ?_⟩
  by_cases h : x = z
  · subst z
    obtain ⟨u,v,f,n,m,g⟩ := l k
    exact ⟨u,by simp only [mem_insert,mem_singleton]; grind only,v,by simp only [mem_insert,mem_singleton]; grind only,f,n,m⟩
  by_cases j : y = z
  · subst z
    obtain ⟨u,v,f,n,m,g⟩ := r k
    exact ⟨u,by simp only [mem_insert,mem_singleton]; grind only,v,by simp only [mem_insert,mem_singleton]; grind only,f,n,m⟩
  exact ⟨x,by simp,y,by simp,e,h,j⟩

/-- Each demander owns at least four distinct arrivals. Each supplier
can be asked to leave any one of its vertices alone, with at most three
exceptions in the entire system. -/
theorem reserve {ι κ : Type} [Finite ι] [Finite κ]
    (E : ι → V → V → Prop) (A : κ → Finset V)
    (many : ∀ k, 4 ≤ (A k).card)
    (sep : ∀ k l z, z ∈ A k → z ∈ A l → k = l)
    (own : ∀ i j x y u v, E i x y → E j u v → x = u ∨ x = v ∨ y = u ∨ y = v → i = j)
    (has : ∀ i, ∃ x y, E i x y)
    (cost : I.card ≤ 3)
    (avoid : ∀ i z, z ∉ I → ∃ x y, E i x y ∧ x ≠ z ∧ y ≠ z) :
    ∃ u v : ι → V, (∀ i, E i (u i) (v i)) ∧
      ∀ k, ∃ z ∈ A k, ∀ i, u i ≠ z ∧ v i ≠ z := by
  let _ := Fintype.ofFinite ι
  choose U size init skip using fun i => four_support (E i) (has i) (avoid i)
  let N (k : κ) := univ.filter (fun i => ∃ z ∈ A k, z ∉ I ∧ z ∈ U i ∧
    ∃ x y, E i x y ∧ (x = z ∨ y = z))
  -- Discard unused vertices of the four-element supports.
  let live (z : V) := ∃ i x y, x ∈ U i ∧ y ∈ U i ∧ E i x y ∧ (x = z ∨ y = z)
  let J := {k : κ // ∀ z ∈ A k, live z}
  have hall (s : Finset J) : s.card ≤ (s.biUnion (fun j => N j.val)).card := by
    let F (j : J) := A j.val
    let W := s.biUnion (fun j => N j.val)
    have dis : (↑s : Set J).PairwiseDisjoint F := by
      intro i _ j _ n
      exact disjoint_left.mpr fun z a b => n (Subtype.ext (sep _ _ z a b))
    have low : s.card * 4 ≤ (s.biUnion F).card := by
      rw [card_biUnion dis]
      simpa using (sum_le_sum (s := s) (f := fun _ => 4) (g := fun j => (F j).card)
        (fun j _ => many j.val))
    have sub : s.biUnion F ⊆ I ∪ W.biUnion U := by
      intro z h
      obtain ⟨j,m,k⟩ := mem_biUnion.mp h
      by_cases l : z ∈ I
      · exact mem_union_left _ l
      obtain ⟨i,x,y,a,b,e,t⟩ := j.property z k
      have p : z ∈ U i := t.elim (fun r => r ▸ a) (fun r => r ▸ b)
      have q : i ∈ N j.val := mem_filter.mpr ⟨mem_univ _,z,k,l,p,x,y,e,t⟩
      exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_biUnion.mpr ⟨j,m,q⟩,p⟩)
    have up := (card_le_card sub).trans (card_union_le ..)
    have b : (W.biUnion U).card ≤ W.card * 4 :=
      card_biUnion_le.trans (by simpa using sum_le_card_nsmul W (fun i => (U i).card) 4 (fun i _ => size i))
    change s.card ≤ W.card
    omega
  obtain ⟨p,inj,ok⟩ := (all_card_le_biUnion_card_iff_existsInjective' (fun j : J => N j.val)).mp hall
  choose z mem neq prop using fun j => (mem_filter.mp (ok j)).2
  have select (i : ι) : ∃ x ∈ U i, ∃ y ∈ U i, E i x y ∧
      ∀ j, p j = i → x ≠ z j ∧ y ≠ z j := by
    by_cases h : ∃ j, p j = i
    · obtain ⟨j,rfl⟩ := h
      obtain ⟨x,a,y,b,e,t⟩ := skip (p j) (z j) (neq j)
      exact ⟨x,a,y,b,e,fun l r => (inj r).symm ▸ t⟩
    obtain ⟨x,a,y,b,e⟩ := init i
    exact ⟨x,a,y,b,e,fun j r => (h ⟨j,r⟩).elim⟩
  choose u a v b e keep using select
  refine ⟨u,v,e,fun k => ?_⟩
  by_contra block
  have stuck (w) (m : w ∈ A k) : ∃ i, u i = w ∨ v i = w := by
    by_contra! n
    exact block ⟨w,m,n⟩
  have l (w) (m : w ∈ A k) : live w := by
    obtain ⟨i,r⟩ := stuck w m
    exact ⟨i,u i,v i,a i,b i,e i,r⟩
  let j : J := ⟨k,l⟩
  obtain ⟨i,r⟩ := stuck _ (mem j)
  obtain ⟨_,x,y,h,t⟩ := prop j
  have eq := own _ _ _ _ _ _ h (e i) (by grind)
  have := keep i j eq
  grind

end ReturnTree
end ThreeEdges.Boundary
